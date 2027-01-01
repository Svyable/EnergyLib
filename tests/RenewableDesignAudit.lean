-- SPDX-License-Identifier: 0BSD
module
import EnergyLib.Grid.RenewableDesign

#print axioms EnergyLib.Grid.RenewableDesign.Project.mk
#print axioms EnergyLib.Grid.RenewableDesign.Project.supply
#print axioms EnergyLib.Grid.RenewableDesign.Project.arcs
#print axioms EnergyLib.Grid.RenewableDesign.Project.supply_nonneg
#print axioms EnergyLib.Grid.RenewableDesign.Project.arcs_nonneg

namespace RenewableRegression

open EnergyLib.Grid EnergyLib.Grid.RenewableDesign
noncomputable section

-- Hour false is sunny, hour true has one quarter of its yield.
def demand (_ : Unit) (i : Bool) : ℝ := if i then 2 else 1

def solar : Project Unit Bool where
  supply := fun _ i => if i then 1 / 4 else 1
  arcs := 0
  supply_nonneg := by
    intro _ i
    change (0 : ℝ) ≤ if i then 1 / 4 else 1
    cases i <;> norm_num
  arcs_nonneg := le_rfl

def store : Project Unit Bool where
  supply := 0
  arcs := fun _ i j => if i = false ∧ j = true then 1 else 0
  supply_nonneg := le_rfl
  arcs_nonneg := by
    intro _ i j
    change (0 : ℝ) ≤ if i = false ∧ j = true then 1 else 0
    split <;> norm_num

-- The dispatch, including the exact forward stock, is exhibited directly.
example : Plan demand 0 solar store (12 / 5) (7 / 5) := by
  let f : Bool → Bool → ℝ := fun i j => if i = false ∧ j = true then 7 / 5 else 0
  refine ⟨by norm_num, by norm_num, fun _ => ⟨f, ⟨?_, ?_⟩, ?_⟩⟩
  · intro i j
    cases i <;> cases j <;> norm_num [f]
  · intro i j
    cases i <;> cases j <;> norm_num [f, rating, solar, store]
  · intro i
    cases i <;> norm_num [EnergyLib.Grid.residual, load, demand, solar, store, f, Fintype.sum_bool]

-- The entire two-hour optimality certificate has just these two weights.
example : EnergyLib.TwoProjects.Priced (shortfall demand 0) (gain solar) (gain store)
    ((), Finset.univ) ((), {true}) (3 / 5) 1 (19 / 5) := by
  have hc : (Finset.univ : Finset Bool) \ {true} = {false} := by decide
  simp only [EnergyLib.TwoProjects.Priced, gain, shortfall, EnergyLib.Grid.incoming,
    Finset.sum_singleton, hc, Finset.sdiff_self, Finset.sum_empty]
  norm_num [demand, solar, store, Fintype.sum_bool]

-- No cheaper split can work. Both the total and the second-hour cuts matter.
example {x y : ℝ} (h : Plan demand 0 solar store x y) : 19 / 5 ≤ x + y := by
  obtain ⟨f, hf, hr⟩ := h.2.2 ()
  have h₁ := hr false
  have h₂ := hr true
  have hc : f false true ≤ rating 0 solar store x y () false true := hf.2 _ _
  have hn : 0 ≤ f true false := hf.1 _ _
  norm_num [EnergyLib.Grid.residual, load, rating, demand, solar, store, Fintype.sum_bool] at h₁ h₂ hc
  linarith only [h₁, h₂, hc, hn]

-- Even two individually affordable rows can require twice the budget together.
example : ∀ x y : ℝ, EnergyLib.TwoProjects.Covers (fun _ : Bool => 1)
    (fun i => if i then 1 else 0) (fun i => if i then 0 else 1) x y → 2 ≤ x + y := by
  intro x y h
  have hp := h.2.2 true
  have hq := h.2.2 false
  norm_num at hp hq
  linarith only [hp, hq]

-- Zero-return obstruction, even for an arbitrarily large budget.
example (z : ℝ) : ¬ ∃ x y, EnergyLib.TwoProjects.Covers (fun _ : Unit => 1)
    0 0 x y ∧ x + y ≤ z := by
  rintro ⟨x, y, h, _⟩
  have hp := h.2.2 ()
  norm_num at hp

end
end RenewableRegression
