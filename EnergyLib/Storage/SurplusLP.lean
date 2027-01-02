-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.FirmSurplus

/-!
# A linear program for firm renewable supply

One shared boundary level couples the profiles. Each profile has one stock variable
per boundary. Stocks in a certificate are lower bounds, so the inequalities permit
disposing of stored energy on paper. The converse proves that a physical dispatch
can always realize the load without that permission.

For fixed efficiencies the inequalities are linear even if generation, power ratings,
capacity and the target load are all decision variables. No transition pairs, integer
mode variables or bounds on the number of switches are needed.
-/

@[expose] public section
namespace EnergyLib.Storage.FirmSurplus

noncomputable section

variable {ι : Type*} {day : ℕ} {C z L : ℝ} {b : Battery} {g : ι → ℕ → ℝ}
  {f x : ℕ → ℝ}

/-- A profile can start at z and finish at or above z. -/
def Boundary (day : ℕ) (C z : ℝ) (f x : ℕ → ℝ) : Prop :=
  x 0 = z ∧ z ≤ x day ∧ (∀ i ≤ day, 0 ≤ x i ∧ x i ≤ C) ∧
    ∀ i < day, x (i+1) - x i ≤ f i

theorem Boundary.interval (h : Boundary day C z f x) {i j : ℕ}
    (hij : i ≤ j) (hj : j ≤ day) :
    x j ≤ x i + cumEnergy f j - cumEnergy f i := by
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ j _ ih =>
    rw [prefix_succ]
    linarith only [ih (by omega), h.2.2.2 j hj]

/-- The worst prefix deficit is a common starting stock. This converts the
pairwise switching tests into separate constraints sharing just one scalar. -/
theorem common_boundary_iff [Fintype ι] [Nonempty ι] (net : ι → ℕ → ℝ) :
    DayTest day net C ↔ ∃ z, ∀ a, ∃ x, Boundary day C z (net a) x := by
  constructor
  · intro h
    let p := fun a => -minPrefix day (net a)
    obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    have low (a : ι) (i : ℕ) (hi : i ≤ day) : 0 ≤ p w + cumEnergy (net a) i := by
      have ha := Finset.le_sup' p (Finset.mem_univ a)
      rw [hw] at ha
      unfold p at ha ⊢
      linarith only [ha, (prefix_mem_interval (net a) hi).1]
    have off : 0 ≤ C - p w := by
      obtain ⟨i, hi, ei⟩ := minPrefix_attained day (net w)
      have hh := (maxDrawdown_le_iff _ _ _).mp (h.2.1 w) 0 i (Nat.zero_le _) hi
      rw [prefix_zero, ei] at hh
      unfold p
      linarith only [hh]
    refine ⟨p w, fun a => ⟨spillState (net a) C (C - p w), ?_, ?_, ?_, ?_⟩⟩
    · simp [spillState, runningHigh]
    · unfold spillState
      rcases runningHigh_attained (net a) (C - p w) day with e | ⟨i, hi, e⟩
      · rw [e]
        linarith only [h.1 a]
      · rw [e]
        unfold p
        linarith only [h.2.2 a w, (prefix_mem_interval (net a) hi).2]
    · intro j hj
      unfold spillState
      constructor
      · rcases runningHigh_attained (net a) (C - p w) j with e | ⟨i, hi, e⟩
        · rw [e]
          linarith only [low a j hj]
        · rw [e]
          linarith only [(maxDrawdown_le_iff _ _ _).mp (h.2.1 a) i j hi hj]
      · linarith only [prefix_le_runningHigh (net a) off (le_refl j)]
    · intro i _
      rw [spillState_clip]
      exact sub_le_iff_le_add'.mpr (min_le_right _ _)
  · rintro ⟨z, hx⟩
    refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
    · obtain ⟨x, h⟩ := hx a
      have q := h.interval (Nat.zero_le day) le_rfl
      rw [h.1, prefix_zero] at q
      linarith only [q, h.2.1]
    · obtain ⟨x, h⟩ := hx a
      rw [maxDrawdown_le_iff]
      intro i j hij hj
      linarith only [h.interval hij hj, (h.2.2.1 i (hij.trans hj)).2, (h.2.2.1 j hj).1]
    · obtain ⟨x, ha⟩ := hx a
      obtain ⟨y, hb⟩ := hx b
      obtain ⟨i, hi, ei⟩ := maxPrefix_attained day (net a)
      obtain ⟨j, hj, ej⟩ := minPrefix_attained day (net b)
      have qa := ha.interval hi le_rfl
      have qb := hb.interval (Nat.zero_le j) hj
      rw [ei] at qa
      rw [hb.1, prefix_zero, ej] at qb
      linarith only [qa, qb, ha.2.1, (ha.2.2.1 i hi).2, (hb.2.2.1 j hj).1]

/-- The hypograph of the best stock increment has only three linear inequalities.
Passivity orders the two slopes at the change from deficit to surplus. -/
theorem step_iff (v : Valid b) (u L t : ℝ) :
    t ≤ fill b L u - draw b L u ↔
      t ≤ b.charge * b.input ∧ t ≤ b.charge * (u - L) ∧ t * b.discharge ≤ u - L := by
  unfold fill draw
  rcases le_total L u with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h), zero_div, sub_zero]
    have aux : b.charge * (u - L) * b.discharge ≤ u - L :=
      (mul_le_of_le_one_right (mul_nonneg v.charge.le (sub_nonneg.mpr h))
        v.discharge_le).trans (mul_le_of_le_one_left (sub_nonneg.mpr h) v.charge_le)
    constructor
    · intro ht
      have hp := ht.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) v.charge.le)
      exact ⟨ht.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) v.charge.le), hp,
        (mul_le_mul_of_nonneg_right hp v.discharge.le).trans aux⟩
    · rintro ⟨hi, hg, _⟩
      rcases le_total b.input (u - L) with hi' | hi'
      · rwa [min_eq_left hi']
      · rwa [min_eq_right hi']
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h),
      min_eq_right v.input, mul_zero, zero_sub, ← neg_div, neg_sub, le_div_iff₀ v.discharge]
    refine ⟨fun ht => ?_, fun h' => h'.2.2⟩
    have hn : t ≤ 0 := by
      have h0 : t ≤ 0 / b.discharge := (le_div_iff₀ v.discharge).mpr (ht.trans (sub_nonpos.mpr h))
      simpa using h0
    have hu : t ≤ u - L := by
      have hm := mul_le_mul_of_nonpos_left v.discharge_le hn
      linarith only [ht, hm]
    have ha := mul_le_mul_of_nonpos_right v.charge_le (sub_nonpos.mpr h)
    exact ⟨hn.trans (mul_nonneg v.charge.le v.input), by linarith only [hu, ha], ht⟩

/-- One linear feasibility problem, of size proportional to the number of input slots.
The entries of x outside the given boundaries are unconstrained and never used. -/
def LinearTest (b : Battery) (day : ℕ) (g : ι → ℕ → ℝ) (L : ℝ) : Prop :=
  0 ≤ L ∧ (∀ a i, i < day → L ≤ g a i + b.output) ∧
  ∃ z : ℝ, ∀ a, ∃ x : ℕ → ℝ, x 0 = z ∧ z ≤ x day ∧
    (∀ i ≤ day, 0 ≤ x i ∧ x i ≤ b.capacity) ∧
    ∀ i < day, x (i+1) - x i ≤ b.charge * b.input ∧
      x (i+1) - x i ≤ b.charge * (g a i - L) ∧
      (x (i+1) - x i) * b.discharge ≤ g a i - L

/-- Exact LP reduction, including feasibility at the maximum. -/
theorem firm_linear_iff [Fintype ι] [Nonempty ι] (v : Valid b) (hd : 0 < day) :
    Firm b day g L ↔ LinearTest b day g L := by
  rw [firm_iff v hd, allOrders_iff hd
    (fun _ _ _ => draw_nonneg v _ _) (fun _ _ _ => fill_nonneg v _ _), sub_zero,
    common_boundary_iff]
  simp only [Boundary, surplus, step_iff v, LinearTest]

end

end EnergyLib.Storage.FirmSurplus
