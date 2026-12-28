-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Reliability

/-!
# E065. One firm retirement across simultaneous adequacy constraints

All powers are in kW. Replacement is available in the indicated scenario.
No probability, storage trajectory or dispatch assumption is implicit.
-/

public section
namespace EnergyLib.Foundations.Reliability

variable {f x d p : ℝ}

/-- The signed upper endpoint must be kept even when it is negative. -/
theorem retirement_iff :
    firmRetirementFeasible f x d p ↔ 0 ≤ x ∧ x ≤ min f (f + p - d) := by
  unfold firmRetirementFeasible
  rw [le_min_iff]
  constructor <;> rintro ⟨a, b, c⟩ <;> exact ⟨a, b, by linarith⟩

theorem retirement_exists_iff :
    (∃ r, firmRetirementFeasible f r d p) ↔ 0 ≤ min f (f + p - d) := by
  simp only [retirement_iff]
  exact ⟨fun ⟨_, a, b⟩ => a.trans b, fun h => ⟨_, h, le_rfl⟩⟩

theorem retirement_greatest (h : 0 ≤ min f (f + p - d)) :
    IsGreatest {r | firmRetirementFeasible f r d p} (min f (f + p - d)) :=
  ⟨retirement_iff.mpr ⟨h, le_rfl⟩, fun _ hr => (retirement_iff.mp hr).2⟩

theorem retirement_deficit : ¬ ∃ r, firmRetirementFeasible 4 r 6 1 := by
  rw [retirement_exists_iff, le_min_iff]
  norm_num

variable {n : ℕ} [NeZero n] (firm : ℝ) (load supply : Fin n → ℝ)

/-- A shared decision is constrained by the smallest signed headroom. -/
theorem retirement_all_iff (r : ℝ) :
    (0 ≤ r ∧ r ≤ firm ∧
      adequateInAllScenarios n (fun i => firm - r + supply i) load) ↔
    0 ≤ r ∧ r ≤ min firm (Finset.univ.inf' Finset.univ_nonempty
      (fun i => firm + supply i - load i)) := by
  simp only [adequateInAllScenarios, le_min_iff, Finset.le_inf'_iff,
    Finset.mem_univ, forall_const]
  constructor <;> rintro ⟨a, b, c⟩ <;> refine ⟨a, b, fun i => ?_⟩ <;> linarith [c i]

/-- One scenario certifies the full feasible set, even when it is empty. -/
theorem retirement_witness :
    ∃ i, ∀ r, (0 ≤ r ∧ r ≤ firm ∧
      adequateInAllScenarios n (fun j => firm - r + supply j) load) ↔
      firmRetirementFeasible firm r (load i) (supply i) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j => firm + supply j - load j)
  exact ⟨i, fun r => by rw [retirement_all_iff, hi, retirement_iff]⟩

/-- The computed endpoint is attained exactly when any common decision exists. -/
theorem retirement_optimum_iff :
    let S := {r : ℝ | 0 ≤ r ∧ r ≤ firm ∧
      adequateInAllScenarios n (fun i => firm - r + supply i) load}
    S.Nonempty ↔ IsGreatest S (min firm (Finset.univ.inf' Finset.univ_nonempty
      (fun i => firm + supply i - load i))) := by
  dsimp only
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨a, b⟩ := (retirement_all_iff firm load supply r).mp hr
    exact ⟨(retirement_all_iff firm load supply _).mpr ⟨a.trans b, le_rfl⟩,
      fun t ht => ((retirement_all_iff firm load supply t).mp ht).2⟩
  · exact fun h => ⟨_, h.1⟩

/-- The evening peak in the interactive example. -/
theorem retirement_evening :
    IsGreatest {r | firmRetirementFeasible 100 r 106 18} 12 := by
  have h : min (100 : ℝ) (100 + 18 - 106) = 12 := by
    rw [min_eq_right (by norm_num : (100 : ℝ) + 18 - 106 ≤ 100)]
    norm_num
  rw [← h]
  exact retirement_greatest (by rw [h]; norm_num)

end EnergyLib.Foundations.Reliability
