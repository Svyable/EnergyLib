-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Dependence.Range

/-!
# What a measured regime removes

Suppose each hour has a recorded regime, such as night or season, and both
marginals are known in every regime. Dependence stays unknown inside a regime.
The exact range is then the weighted average of the regime ranges.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset

variable {ι κ ζ : Type*} [Fintype ι] [Fintype κ] [Fintype ζ]

/-- Average over regimes. -/
def pool (r : ζ → ℝ) (a : ζ → ι → ℝ) (i : ι) : ℝ := ∑ z, r z * a z i

/-- Event mass with a separate joint law in each regime. -/
def regimeMass (r : ζ → ℝ) (P : ζ → ι → κ → ℝ) (A : ι → κ → Prop) [∀ i j, Decidable (A i j)] : ℝ :=
  ∑ z, r z * eventMass (P z) A

variable {r : ζ → ℝ} {a : ζ → ι → ℝ} {b : ζ → κ → ℝ} {w : ι → ℝ} {s : κ → ℝ}
  {A : ι → κ → Prop} [∀ i j, Decidable (A i j)]

theorem masses_pool (hr : Masses r) (ha : ∀ z, Masses (a z)) : Masses (pool r a) := by
  refine ⟨fun i => sum_nonneg fun z _ => mul_nonneg (hr.nonneg z) ((ha z).nonneg i), ?_⟩
  unfold pool
  rw [sum_comm]
  simp_rw [← mul_sum, (ha _).total, mul_one, hr.total]

/-- Regime laws average to a joint law of the pooled marginals. -/
theorem joint_pool (hr : Masses r) {P : ζ → ι → κ → ℝ} (hP : ∀ z, Joint (a z) (b z) (P z)) :
    Joint (pool r a) (pool r b) fun i j => ∑ z, r z * P z i j := by
  refine ⟨fun i j => sum_nonneg fun z _ => mul_nonneg (hr.nonneg z) ((hP z).nonneg i j),
    fun i => ?_, fun j => ?_⟩ <;> rw [sum_comm] <;> unfold pool <;>
      refine sum_congr rfl fun z _ => ?_ <;> rw [← mul_sum]
  · rw [(hP z).row]
  · rw [(hP z).col]

theorem regimeMass_eq (P : ζ → ι → κ → ℝ) :
    regimeMass r P A = eventMass (fun i j => ∑ z, r z * P z i j) A := by
  unfold regimeMass eventMass
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : A i j <;> simp [h]

variable [Nonempty ι]

/-- **Exact worst case with regimes.** -/
theorem regime_isGreatest (hr : Masses r) (ha : ∀ z, Masses (a z)) (hb : ∀ z, Masses (b z))
    (hA : Downward w s A) :
    IsGreatest {m | ∃ P : ζ → ι → κ → ℝ, (∀ z, Joint (a z) (b z) (P z)) ∧ regimeMass r P A = m}
      (∑ z, r z * worst (a z) (b z) w A) := by
  constructor
  · choose P hP h using fun z => (worst_isGreatest (ha z) (hb z) hA).1
    exact ⟨P, hP, sum_congr rfl fun z _ => by rw [h]⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left (eventMass_le_worst (hP z) (ha z) hA) (hr.nonneg z)

/-- **Exact best case with regimes.** -/
theorem regime_isLeast (hr : Masses r) (ha : ∀ z, Masses (a z)) (hb : ∀ z, Masses (b z))
    (hA : Downward w s A) :
    IsLeast {m | ∃ P : ζ → ι → κ → ℝ, (∀ z, Joint (a z) (b z) (P z)) ∧ regimeMass r P A = m}
      (∑ z, r z * (1 - worst (a z) (b z) (-w) fun i j => ¬ A i j)) := by
  constructor
  · choose P hP h using fun z => (best_isLeast (ha z) (hb z) hA).1
    exact ⟨P, hP, sum_congr rfl fun z _ => by rw [h]⟩
  · rintro _ ⟨P, hP, rfl⟩
    exact sum_le_sum fun z _ =>
      mul_le_mul_of_nonneg_left ((best_isLeast (ha z) (hb z) hA).2 ⟨_, hP z, rfl⟩) (hr.nonneg z)

/-- Recording the regime never raises the worst case. -/
theorem regime_le_pooled (hr : Masses r) (ha : ∀ z, Masses (a z)) (hb : ∀ z, Masses (b z))
    (hA : Downward w s A) :
    ∑ z, r z * worst (a z) (b z) w A ≤ worst (pool r a) (pool r b) w A := by
  obtain ⟨P, hP, h⟩ := (regime_isGreatest hr ha hb hA).1
  rw [← h, regimeMass_eq]
  exact eventMass_le_worst (joint_pool hr hP) (masses_pool hr ha) hA

omit [Nonempty ι] in
/-- A regime in which one source is constant, such as solar at night, has no
ambiguity: its event mass is the same under every joint law. -/
theorem constant_source {a : ι → ℝ} {b : κ → ℝ} {P : ι → κ → ℝ} (hP : Joint a b P) {j : κ}
    (hb : ∀ k, k ≠ j → b k = 0) : eventMass P A = ∑ i, if A i j then a i else 0 := by
  have h0 : ∀ i k, k ≠ j → P i k = 0 := fun i k hk =>
    (sum_eq_zero_iff_of_nonneg fun i _ => hP.nonneg i k).1 ((hP.col k).trans (hb k hk)) i
      (mem_univ i)
  refine sum_congr rfl fun i _ => ?_
  have hr : P i j = a i := by
    rw [← hP.row i]
    exact (sum_eq_single j (fun k _ hk => h0 i k hk) (by simp)).symm
  rw [sum_eq_single j (fun k _ hk => by simp [h0 i k hk]) (by simp), hr]

end EnergyLib.Reliability.Dependence
