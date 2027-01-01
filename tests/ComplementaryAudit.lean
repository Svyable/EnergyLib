-- SPDX-License-Identifier: 0BSD
import EnergyLib.Storage.Complementary
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open EnergyLib.Storage

-- Two exclusive production windows force an equal split.
example (x y : ℝ) (hs : x + y = 1) :
    (0 ≤ x ∧ 0 ≤ y ∧ ∀ i : Bool,
      (1 : ℝ) ≤ x * (if i then 2 else 0) + y * (if i then 0 else 2)) ↔
      x = 1 / 2 ∧ y = 1 / 2 := by
  constructor
  · rintro ⟨_, _, h⟩
    have a := h true
    have b := h false
    norm_num at a b
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine ⟨by norm_num, by norm_num, fun i => ?_⟩
    cases i <;> norm_num

-- Even unlimited spending cannot supply a joint dark window.
example (K : ℝ) :
    compulsorySpend (fun _ : Unit => 0) (fun _ => 0) (fun _ => 1) K ≤ 0 ∧
    ¬ (∀ i : Unit, (fun _ : Unit => (0 : ℝ)) i = 0 → (1 : ℝ) ≤ K * 0) := by
  rw [compulsorySpend_le_iff]
  simp

#print axioms EnergyLib.Storage.compulsorySpend
#print axioms EnergyLib.Storage.compulsorySpend_le_iff
#print axioms EnergyLib.Storage.split_rows_iff
#print axioms EnergyLib.Storage.mixedYield
#print axioms EnergyLib.Storage.windowEnergy_mixedYield
#print axioms EnergyLib.Storage.mixed_budget_iff
