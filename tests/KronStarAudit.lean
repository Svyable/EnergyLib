-- SPDX-License-Identifier: 0BSD
module

import EnergyLib.Grid.KronStar

open EnergyLib.Grid.KronStar
open EnergyLib.Foundations.Transmission
open scoped BigOperators

noncomputable section

-- Equal spoke coefficients and three terminal phases (0, 0, 3).
private def g : Fin 3 → ℝ := fun _ => 1
private def x : Fin 3 → ℝ := fun i => if i = 2 then 3 else 0

example : total g = 3 := by
  norm_num [total, g, Fin.sum_univ_three]

example : center g x = 1 := by
  norm_num [center, total, g, x, Fin.sum_univ_three]

example : form g x (center g x) = 6 := by
  norm_num [form, center, total, g, x, Fin.sum_univ_three]

-- Every reduced pair satisfies 3/2, yet the original third spoke does not.
example : ∀ i j, edgeFeasible (meshFlow g x i j) (3/2) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [meshFlow, pairWeight, dcLineFlow, total, g, x, edgeFeasible, Fin.sum_univ_three]

example : terminalFlow g x 2 = 2 := by
  norm_num [terminalFlow, dcLineFlow, center, total, g, x, Fin.sum_univ_three]

example : ¬ edgeFeasible (terminalFlow g x 2) (3/2) := by
  norm_num [terminalFlow, dcLineFlow, center, total, g, x, edgeFeasible, Fin.sum_univ_three]

-- Zero-weight spokes are allowed when the total is positive.
example : center (fun i : Fin 2 => if i = 0 then 0 else 2)
    (fun i => if i = 0 then 100 else 3) = 3 := by
  norm_num [center, total, Fin.sum_univ_two]

#print axioms EnergyLib.Grid.KronStar.total
#print axioms EnergyLib.Grid.KronStar.center
#print axioms EnergyLib.Grid.KronStar.form
#print axioms EnergyLib.Grid.KronStar.pairWeight
#print axioms EnergyLib.Grid.KronStar.terminalFlow
#print axioms EnergyLib.Grid.KronStar.meshFlow
#print axioms EnergyLib.Grid.KronStar.dcLineFlow_swap
#print axioms EnergyLib.Grid.KronStar.dcLineFlow_shift
#print axioms EnergyLib.Grid.KronStar.sum_centered
#print axioms EnergyLib.Grid.KronStar.center_balance
#print axioms EnergyLib.Grid.KronStar.form_decomposition
#print axioms EnergyLib.Grid.KronStar.form_min
#print axioms EnergyLib.Grid.KronStar.form_eq_min_iff
#print axioms EnergyLib.Grid.KronStar.pairWeight_nonneg
#print axioms EnergyLib.Grid.KronStar.pairWeight_symm
#print axioms EnergyLib.Grid.KronStar.mesh_antisymm
#print axioms EnergyLib.Grid.KronStar.sum_meshFlow
#print axioms EnergyLib.Grid.KronStar.form_pair
#print axioms EnergyLib.Grid.KronStar.terminal_capacity_iff
