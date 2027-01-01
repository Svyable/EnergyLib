-- SPDX-License-Identifier: 0BSD
import EnergyLib.Grid.ConservedMeter
import Mathlib.Tactic

open EnergyLib.Grid.ConservedMeter

namespace EnergyLib.ConservedMeterAudit

/-- The second meter can compensate two units, not all five of the first meter. -/
theorem two_meter_sharp : sharpTolerance (![5, 2] : Fin 2 → ℝ) 0 = 2 := by
  have h : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
  norm_num [sharpTolerance, otherTolerance, h]

/-- The upper bound is attained at this selected meter. -/
theorem balanced_attainer : (∑ j : Fin 2, (![2, -2] : Fin 2 → ℝ) j) = 0 ∧
    (∀ j : Fin 2, |(![2, -2] : Fin 2 → ℝ) j| ≤ (![5, 2] : Fin 2 → ℝ) j) ∧
    (![2, -2] : Fin 2 → ℝ) 0 = sharpTolerance (![5, 2] : Fin 2 → ℝ) 0 := by
  refine ⟨by norm_num [Fin.sum_univ_two], ?_, by norm_num [two_meter_sharp]⟩
  intro j
  fin_cases j <;> norm_num

/-- If total is unknown, error five is compatible with the box but exceeds two. -/
theorem unknown_total_falsifier :
    (∀ j : Fin 2, |(![5, 0] : Fin 2 → ℝ) j| ≤ (![5, 2] : Fin 2 → ℝ) j) ∧
      sharpTolerance (![5, 2] : Fin 2 → ℝ) 0 < |(![5, 0] : Fin 2 → ℝ) 0| := by
  refine ⟨?_, by norm_num [two_meter_sharp]⟩
  intro j
  fin_cases j <;> norm_num

end EnergyLib.ConservedMeterAudit
