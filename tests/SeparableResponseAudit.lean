-- SPDX-License-Identifier: 0BSD
import EnergyLib.Grid.SeparableResponse
import Mathlib.Tactic

open EnergyLib.Grid.SeparableResponse
open Kronecker

namespace EnergyLib.SeparableResponseAudit

/-- A single output of the first kernel uses weights (1,2), the second (3,4). -/
noncomputable def A : Matrix Unit (Fin 2) ℝ := fun _ k => (![1, 2] : Fin 2 → ℝ) k
noncomputable def B : Matrix Unit (Fin 2) ℝ := fun _ k => (![3, 4] : Fin 2 → ℝ) k

/-- Separate response values 5 and 11 give the full product response 55. -/
theorem product_fixture :
    ((A ⊗ₖ B).mulVec (productSignal (![1, 2] : Fin 2 → ℝ) (![1, 2] : Fin 2 → ℝ))) ((),()) =
      55 := by
  rw [product_response]
  norm_num [A, B, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Uniform common-bit and opposite-bit joint laws; both have identical marginals. -/
noncomputable def diagonalLaw (i j : Fin 2) : ℝ := if i = j then 1 / 2 else 0
noncomputable def offDiagonalLaw (i j : Fin 2) : ℝ := if i = j then 0 else 1 / 2

/-- Equal marginals do not justify a product response model. -/
theorem marginal_falsifier :
    (∀ i : Fin 2, (∑ j : Fin 2, diagonalLaw i j) = ∑ j : Fin 2, offDiagonalLaw i j) ∧
    (∀ j : Fin 2, (∑ i : Fin 2, diagonalLaw i j) = ∑ i : Fin 2, offDiagonalLaw i j) ∧
    diagonalLaw 1 1 ≠ offDiagonalLaw 1 1 := by
  refine ⟨?_, ?_, by norm_num [diagonalLaw, offDiagonalLaw]⟩
  · intro i
    fin_cases i <;> norm_num [diagonalLaw, offDiagonalLaw, Fin.sum_univ_two]
  · intro j
    fin_cases j <;> norm_num [diagonalLaw, offDiagonalLaw, Fin.sum_univ_two]

end EnergyLib.SeparableResponseAudit
