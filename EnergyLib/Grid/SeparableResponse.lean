-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic

/-!
# Separable finite subsystem response

For two independent finite linear response kernels, native Kronecker product
composition enables evaluation with the two marginal calculations instead of
forming the whole product matrix. The product assumption is structural, not
a consequence of matching row sums or marginal profiles. No AC-grid or
statistical independence claim is inferred from shared marginals alone.
This finite compositional mechanism is motivated by tensor-additivity and
product-refinement ideas, with no arithmetic conjecture assumed.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.SeparableResponse

open Finset Matrix Kronecker

variable {ι κ α β : Type*} [Fintype α] [Fintype β]

/-- Product signal on two finite subsystem indices. -/
def productSignal (x : α → ℝ) (y : β → ℝ) : α × β → ℝ :=
  fun p => x p.1 * y p.2

/-- A native Kronecker response on a separable signal factors exactly. -/
theorem product_response (A : Matrix ι α ℝ) (B : Matrix κ β ℝ)
    (x : α → ℝ) (y : β → ℝ) (i : ι) (j : κ) :
    ((A ⊗ₖ B).mulVec (productSignal x y)) (i,j) =
      (A.mulVec x) i * (B.mulVec y) j := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, productSignal,
    Matrix.kronecker_apply, sum_mul_sum]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

/-- Product-kernel row sums are the products of the individual row sums. -/
theorem product_row_sum (A : Matrix ι α ℝ) (B : Matrix κ β ℝ) (i : ι) (j : κ) :
    (∑ p : α × β, (A ⊗ₖ B) (i,j) p) =
      (∑ k, A i k) * (∑ l, B j l) := by
  simpa [Matrix.mulVec, dotProduct, productSignal] using
    product_response A B (fun _ => 1) (fun _ => 1) i j

/-- Native Kronecker composition gives the sequential subsystem response identity. -/
theorem sequential_response {γ δ : Type*} [Fintype γ] [Fintype δ]
    (A : Matrix ι α ℝ) (B : Matrix κ β ℝ)
    (C : Matrix α γ ℝ) (D : Matrix β δ ℝ)
    (x : γ → ℝ) (y : δ → ℝ) (i : ι) (j : κ) :
    (((A ⊗ₖ B) * (C ⊗ₖ D)).mulVec (productSignal x y)) (i,j) =
      ((A * C).mulVec x) i * ((B * D).mulVec y) j := by
  rw [← Matrix.mul_kronecker_mul]
  exact product_response (A * C) (B * D) x y i j

end EnergyLib.Grid.SeparableResponse
