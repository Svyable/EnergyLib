-- SPDX-License-Identifier: 0BSD
import EnergyLib.Reliability.Retirement
import EnergyLib.Storage.PrefixCapacity
import EnergyLib.Foundations.DemandSupply

/-!
# Firm retirement during one discharge-only outage

Powers are grid-side kW, times hours, stored energy kWh. Load may be net of
exogenous supply. Surplus can be spilled but cannot recharge the device.
-/

namespace EnergyLib.Outage

open EnergyLib.Storage EnergyLib.Foundations.Reliability EnergyLib.Foundations.DemandSupply
noncomputable section

variable {n : ℕ} {F r P B C R η : ℝ} {D h : ℕ → ℝ}

/-- Actual dispatch and stored-energy trajectory, including both boundaries. -/
def Supports (n : ℕ) (F r P B C R η : ℝ) (D h : ℕ → ℝ) : Prop :=
  0 ≤ r ∧ r ≤ F ∧ ∃ q state : ℕ → ℝ,
    (∀ i < n, 0 ≤ q i ∧ q i ≤ P ∧ firmRetirementFeasible F r (D i) (q i)) ∧
    Feasible n R C B (fun i => -(q i * h i / η)) state

/-- For nonnegative discharge the final boundary and start control every prefix. -/
theorem trajectory_iff {q : ℕ → ℝ} (he : 0 < η)
    (hh : ∀ i < n, 0 < h i) (hq : ∀ i < n, 0 ≤ q i) :
    (∃ state, Feasible n R C B (fun i => -(q i * h i / η)) state) ↔
      B ≤ C ∧ (∑ i ∈ Finset.range n, q i * h i) ≤ (B - R) * η := by
  rw [exists_feasible_iff]
  have eq (k : ℕ) : cumEnergy (fun i => -(q i * h i / η)) k =
      -((∑ i ∈ Finset.range k, q i * h i) / η) := by
    simp only [cumEnergy, Finset.sum_neg_distrib, Finset.sum_div]
  constructor
  · intro a
    have hn := (a n le_rfl).1
    rw [eq] at hn
    exact ⟨by simpa using (a 0 (Nat.zero_le n)).2, (div_le_iff₀ he).mp (by linarith)⟩
  · rintro ⟨hb, ha⟩ k hk
    rw [eq]
    have pos (i : ℕ) (hi : i ∈ Finset.range n) : 0 ≤ q i * h i :=
      mul_nonneg (hq i (Finset.mem_range.mp hi)) (hh i (Finset.mem_range.mp hi)).le
    have sub := Finset.range_mono hk
    have lo : 0 ≤ (∑ i ∈ Finset.range k, q i * h i) / η :=
      div_nonneg (Finset.sum_nonneg fun i hi => pos i (sub hi)) he.le
    have up : (∑ i ∈ Finset.range k, q i * h i) / η ≤ B - R :=
      (div_le_iff₀ he).mpr ((Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun i hi _ => pos i hi)).trans ha)
    constructor <;> linarith

/-- Least dispatch is the pointwise shortfall. It simultaneously minimizes energy. -/
theorem supports_iff (he : 0 < η) (hp : 0 ≤ P) (hh : ∀ i < n, 0 < h i) :
    Supports n F r P B C R η D h ↔
      0 ≤ r ∧ r ≤ F ∧ B ≤ C ∧ (∀ i < n, r ≤ F + P - D i) ∧
      (∑ i ∈ Finset.range n, powerShortfall (D i) (F - r) * h i) ≤ (B - R) * η := by
  constructor
  · rintro ⟨a, b, q, state, limits, traj⟩
    obtain ⟨cap, energy⟩ := (trajectory_iff he hh (fun i hi => (limits i hi).1)).mp
      ⟨state, traj⟩
    have bound (i : ℕ) (hi : i < n) :=
      (le_min_iff.mp (retirement_iff.mp (limits i hi).2.2).2).2
    refine ⟨a, b, cap, fun i hi => ?_, le_trans (Finset.sum_le_sum ?_) energy⟩
    · linarith [bound i hi, (limits i hi).2.1]
    · intro i hi
      have lt := Finset.mem_range.mp hi
      apply mul_le_mul_of_nonneg_right _ (hh i lt).le
      unfold powerShortfall netDemand
      exact max_le (limits i lt).1 (by linarith [bound i lt])
  · rintro ⟨a, b, cap, limits, energy⟩
    let q := fun i => powerShortfall (D i) (F - r)
    have hq (i : ℕ) : 0 ≤ q i := le_max_left _ _
    obtain ⟨state, traj⟩ := (trajectory_iff (q := q) he hh (fun i _ => hq i)).mpr
      ⟨cap, energy⟩
    refine ⟨a, b, q, state, fun i hi => ⟨hq i, ?_, ?_⟩, traj⟩
    · change max 0 (D i - (F - r)) ≤ P
      exact max_le hp (by linarith [limits i hi])
    · have hl : D i - (F - r) ≤ q i := le_max_right _ _
      exact retirement_iff.mpr ⟨a, le_min b (by linarith)⟩

/-- The energy ceiling for one nonempty subset of periods. -/
def ceiling (F E : ℝ) (D h : ℕ → ℝ) (s : Finset ℕ) : ℝ :=
  (E + ∑ i ∈ s, (F - D i) * h i) / ∑ i ∈ s, h i

theorem energy_iff {E : ℝ} (hE : 0 ≤ E) (hh : ∀ i < n, 0 < h i) :
    (∑ i ∈ Finset.range n, powerShortfall (D i) (F - r) * h i) ≤ E ↔
    ∀ s : Finset ℕ, s ⊆ Finset.range n → s.Nonempty → r ≤ ceiling F E D h s := by
  have cut (s : Finset ℕ) (sub : s ⊆ Finset.range n) (ne : s.Nonempty) :
      r ≤ ceiling F E D h s ↔ (∑ i ∈ s, (D i - (F - r)) * h i) ≤ E := by
    have pos : 0 < ∑ i ∈ s, h i :=
      Finset.sum_pos (fun i hi => hh i (Finset.mem_range.mp (sub hi))) ne
    unfold ceiling
    rw [le_div_iff₀ pos, Finset.mul_sum]
    have eq : (∑ i ∈ s, (D i - (F - r)) * h i) =
        (∑ i ∈ s, r * h i) - ∑ i ∈ s, (F - D i) * h i := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl (fun i _ => by ring)
    rw [eq]
    constructor <;> intro a <;> linarith
  constructor
  · intro bound s sub ne
    apply (cut s sub ne).mpr
    refine le_trans ?_ (le_trans (Finset.sum_le_sum_of_subset_of_nonneg sub ?_) bound)
    · exact Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (le_max_right _ _) (hh i (Finset.mem_range.mp (sub hi))).le
    · exact fun i hi _ => mul_nonneg (le_max_left _ _) (hh i (Finset.mem_range.mp hi)).le
  · intro bounds
    let s := (Finset.range n).filter fun i => F - r < D i
    have eq : (∑ i ∈ Finset.range n, powerShortfall (D i) (F - r) * h i) =
        ∑ i ∈ s, (D i - (F - r)) * h i := by
      dsimp only [s]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      unfold powerShortfall netDemand
      split
      next a => rw [max_eq_right (sub_nonneg.mpr a.le)]
      next a => rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt a)), zero_mul]
    rw [eq]
    by_cases ne : s.Nonempty
    · have sub : s ⊆ Finset.range n := Finset.filter_subset _ _
      exact (cut s sub ne).mp (bounds s sub ne)
    · simpa [Finset.not_nonempty_iff_eq_empty.mp ne] using hE

/-- All finite upper bounds, including the fleet itself even on an empty horizon. -/
def bounds (n : ℕ) (F P E : ℝ) (D h : ℕ → ℝ) : Finset ℝ :=
  insert F (((Finset.range n).image (fun i => F + P - D i)) ∪
    (((Finset.range n).powerset.filter (fun s => s.Nonempty)).image (ceiling F E D h)))

def limit (n : ℕ) (F P E : ℝ) (D h : ℕ → ℝ) : ℝ :=
  (bounds n F P E D h).min' ⟨F, Finset.mem_insert_self _ _⟩

theorem limit_iff (he : 0 < η) (hp : 0 ≤ P) (hh : ∀ i < n, 0 < h i)
    (hr : R ≤ B) (hc : B ≤ C) :
    Supports n F r P B C R η D h ↔ 0 ≤ r ∧ r ≤ limit n F P ((B - R) * η) D h := by
  rw [supports_iff he hp hh, energy_iff (mul_nonneg (sub_nonneg.mpr hr) he.le) hh]
  unfold limit
  erw [Finset.le_min'_iff]
  unfold bounds
  constructor
  · rintro ⟨a, b, _, power, energy⟩
    refine ⟨a, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with eq | rest
    · rw [eq]; exact b
    rcases Finset.mem_union.mp rest with one | many
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp one
      exact power i (Finset.mem_range.mp hi)
    · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp many
      obtain ⟨sub, ne⟩ := Finset.mem_filter.mp hs
      exact energy s (Finset.mem_powerset.mp sub) ne
  · rintro ⟨a, all⟩
    refine ⟨a, all F (Finset.mem_insert_self _ _), hc, fun i hi => ?_, fun s sub ne => ?_⟩
    · apply all
      exact Finset.mem_insert_of_mem (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
    · apply all
      exact Finset.mem_insert_of_mem (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr sub, ne⟩, rfl⟩))

theorem maximum (he : 0 < η) (hp : 0 ≤ P) (hh : ∀ i < n, 0 < h i)
    (hr : R ≤ B) (hc : B ≤ C)
    (ok : 0 ≤ limit n F P ((B - R) * η) D h) :
    IsGreatest {x | Supports n F x P B C R η D h} (limit n F P ((B - R) * η) D h) :=
  ⟨(limit_iff he hp hh hr hc).mpr ⟨ok, le_rfl⟩,
    fun _ hx => ((limit_iff he hp hh hr hc).mp hx).2⟩


/-- One hour at 106 kW and two at 101 kW. Exactly 20 kWh reach the grid. -/
theorem three_hours :
    IsGreatest {x | Supports 2 100 x 18 30 40 5 (4 / 5)
      (fun i => if i = 0 then 106 else 101) (fun i => if i = 0 then 1 else 2)} 4 := by
  have hh : ∀ i : ℕ, i < 2 → 0 < (if i = 0 then (1 : ℝ) else 2) := by
    intro i _
    split <;> norm_num
  constructor
  · apply (supports_iff (by norm_num : (0 : ℝ) < 4 / 5) (by norm_num : (0 : ℝ) ≤ 18) hh).mpr
    norm_num [powerShortfall, netDemand, Finset.sum_range_succ, max_def]
    intro i _
    split <;> norm_num
  · intro x hx
    obtain ⟨_, _, _, _, e⟩ := (supports_iff (by norm_num : (0 : ℝ) < 4 / 5)
      (by norm_num : (0 : ℝ) ≤ 18) hh).mp hx
    norm_num [powerShortfall, netDemand, Finset.sum_range_succ] at e
    linarith [le_max_right (0 : ℝ) (106 - (100 - x)), le_max_right (0 : ℝ) (101 - (100 - x))]

end
end EnergyLib.Outage
