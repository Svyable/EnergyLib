-- SPDX-License-Identifier: 0BSD
module

import EnergyLib.Storage.DroughtRunSpectrum
import Mathlib.Tactic

namespace EnergyLib.Storage.DroughtTests

open EnergyLib.Storage.DroughtRuns

noncomputable section

/-- Two two-hour droughts with reset separators require exactly two usable units. -/
theorem balanced_capacity (capacity : ℝ) :
    (∃ initial spill state, SpillFeasible 10 0 capacity initial
      (dayTrace 5 (fun _ : ℕ => false) (fun _ : Bool => block 2 1 4)) spill state) ↔
      2 ≤ capacity := by
  have b := trace_capacity_iff (fun _ : Bool => 2) (fun _ : ℕ => false)
    (day := 5) (N := 2) (M := 2) (by decide) (fun _ => by decide)
    (fun _ => le_rfl) ⟨0, by decide, rfl⟩
    (loss := 1) (gain := 4) (reserve := 0) (capacity := capacity)
    (by norm_num) (by norm_num) (fun _ => by norm_num)
  simpa using b

/-- One one-hour and one three-hour run: same number of dark and bright slots
and the same cyclic adjacent-pair counts, but three units are required. -/
theorem clustered_capacity (capacity : ℝ) :
    (∃ initial spill state, SpillFeasible 10 0 capacity initial
      (dayTrace 5 (fun q : ℕ => decide (q = 1))
        (fun a : Bool => block (if a then 3 else 1) 1 4)) spill state) ↔
      3 ≤ capacity := by
  have b := trace_capacity_iff (fun a : Bool => if a then 3 else 1)
    (fun q : ℕ => decide (q = 1)) (day := 5) (N := 2) (M := 3)
    (by decide) (fun a => by cases a <;> decide) (fun a => by cases a <;> decide)
    ⟨1, by decide, rfl⟩ (loss := 1) (gain := 4) (reserve := 0) (capacity := capacity)
    (by norm_num) (by norm_num) (fun a => by cases a <;> norm_num)
  simpa using b

/-- Actual table is (2,2,2,4), counting the padding bright periods as bright. -/
theorem count_control :
    pairCounts 5 [2, 2] = (2, 2, 2, 4) ∧ pairCounts 5 [1, 3] = (2, 2, 2, 4) := by
  decide

/-- A reset gain below the total dark demand is not a valid all-orders hypothesis. -/
theorem reset_premise_control :
    ¬ (0 ≤ cumEnergy (block 3 1 1) 4) := by
  rw [block_prefix]
  norm_num

end
end EnergyLib.Storage.DroughtTests
