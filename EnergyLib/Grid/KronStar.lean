-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
import Mathlib.Tactic

/-!
# Exact elimination of a zero-injection star center

Classical Kron reduction in the finite linearized lossless phase-flow model.
The quadratic identity is a Dirichlet-form calculation; it does not model
AC power flow, electrical dissipation, or device safety. Individual reduced
pair capacities do not replace the original terminal-line constraints.
-/

@[expose] public section
namespace EnergyLib.Grid.KronStar

open scoped BigOperators
open EnergyLib.Foundations.Transmission

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Total star conductance (or linearized phase-flow coefficient). -/
def total (g : ι → ℝ) : ℝ := ∑ i, g i

/-- Weighted harmonic center; the identities below require positive total. -/
def center (g x : ι → ℝ) : ℝ := (∑ i, g i * x i) / total g

/-- Quadratic phase-difference form, not a physical loss measurement. -/
def form (g x : ι → ℝ) (z : ℝ) : ℝ := ∑ i, g i * (x i - z)^2

/-- Reduced pair coefficient; the diagonal is harmless because its flow is zero. -/
def pairWeight (g : ι → ℝ) (i j : ι) : ℝ := g i * g j / total g

/-- Signed terminal-to-center flow at the harmonic center. -/
def terminalFlow (g x : ι → ℝ) (i : ι) : ℝ := dcLineFlow (g i) (x i) (center g x)

/-- Signed reduced pair flow (sum rows once, not a double-counted injection). -/
def meshFlow (g x : ι → ℝ) (i j : ι) : ℝ := dcLineFlow (pairWeight g i j) (x i) (x j)

theorem dcLineFlow_swap (b x y : ℝ) : dcLineFlow b y x = -dcLineFlow b x y := by
  unfold dcLineFlow
  ring

theorem dcLineFlow_shift (b x y c : ℝ) :
    dcLineFlow b (x + c) (y + c) = dcLineFlow b x y := by
  unfold dcLineFlow
  ring

theorem sum_centered (g x : ι → ℝ) (h : 0 < total g) :
    (∑ i, g i * (x i - center g x)) = 0 := by
  have hcenter : center g x * total g = ∑ i, g i * x i :=
    (div_mul_cancel₀ _ (ne_of_gt h))
  calc
    (∑ i, g i * (x i - center g x)) =
        (∑ i, g i * x i) - center g x * total g := by
      simp only [total, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    _ = 0 := by rw [hcenter, sub_self]

/-- Zero center injection, with every spoke counted once. -/
theorem center_balance (g x : ι → ℝ) (h : 0 < total g) :
    (∑ i, dcLineFlow (g i) (center g x) (x i)) = 0 := by
  calc
    (∑ i, dcLineFlow (g i) (center g x) (x i)) =
        ∑ i, -dcLineFlow (g i) (x i) (center g x) :=
      Finset.sum_congr rfl fun i _ => dcLineFlow_swap _ _ _
    _ = 0 := by
      rw [Finset.sum_neg_distrib]
      change -(∑ i, g i * (x i - center g x)) = 0
      rw [sum_centered g x h, neg_zero]

theorem form_decomposition (g x : ι → ℝ) (h : 0 < total g) (z : ℝ) :
    form g x z = form g x (center g x) + total g * (z - center g x)^2 := by
  let c := center g x
  change form g x z = form g x c + total g * (z - c)^2
  have hz : (∑ i, g i * (x i - c)) = 0 := sum_centered g x h
  calc
    form g x z =
        ∑ i, (g i * (x i - c)^2 - 2 * (z-c) * (g i * (x i-c)) +
          g i * (z-c)^2) := by
      unfold form
      exact Finset.sum_congr rfl fun i _ => by ring
    _ = form g x c - 2 * (z-c) * (∑ i, g i * (x i-c)) +
          total g * (z-c)^2 := by
      simp only [form, total, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum, Finset.sum_mul]
    _ = _ := by rw [hz]; ring

theorem form_min (g x : ι → ℝ) (h : 0 < total g) (z : ℝ) :
    form g x (center g x) ≤ form g x z := by
  calc
    form g x (center g x) ≤
        form g x (center g x) + total g * (z - center g x)^2 :=
      le_add_of_nonneg_right (mul_nonneg h.le (sq_nonneg _))
    _ = form g x z := (form_decomposition g x h z).symm

theorem form_eq_min_iff (g x : ι → ℝ) (h : 0 < total g) (z : ℝ) :
    form g x z = form g x (center g x) ↔ z = center g x := by
  constructor
  · intro he
    have hp : total g * (z - center g x)^2 = 0 := by
      linarith only [he, form_decomposition g x h z]
    have hs := (mul_eq_zero.mp hp).resolve_left (ne_of_gt h)
    have hd : z - center g x = 0 := by
      rw [pow_two] at hs
      exact (mul_eq_zero.mp hs).elim id id
    exact sub_eq_zero.mp hd
  · rintro rfl
    rfl

theorem pairWeight_nonneg (g : ι → ℝ) (hg : ∀ i, 0 ≤ g i) (h : 0 < total g) (i j : ι) :
    0 ≤ pairWeight g i j :=
  div_nonneg (mul_nonneg (hg i) (hg j)) h.le

theorem pairWeight_symm (g : ι → ℝ) (i j : ι) : pairWeight g i j = pairWeight g j i := by
  unfold pairWeight
  rw [mul_comm (g i) (g j)]

theorem mesh_antisymm (g x : ι → ℝ) (i j : ι) :
    meshFlow g x j i = -meshFlow g x i j := by
  unfold meshFlow
  rw [pairWeight_symm g j i, dcLineFlow_swap]

/-- Exact terminal-current preservation, rather than individual edge matching. -/
theorem sum_meshFlow (g x : ι → ℝ) (h : 0 < total g) (i : ι) :
    (∑ j, meshFlow g x i j) = terminalFlow g x i := by
  calc
    (∑ j, meshFlow g x i j) =
        (g i / total g) * (∑ j, (g j * x i - g j * x j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold meshFlow pairWeight dcLineFlow
      ring
    _ = g i / total g * (total g * x i - ∑ j, g j * x j) := by
      simp only [total, Finset.sum_sub_distrib, Finset.sum_mul]
    _ = terminalFlow g x i := by
      unfold terminalFlow dcLineFlow center
      field_simp [ne_of_gt h]

/-- Full oriented double sum divided by two equals the reduced quadratic form. -/
theorem form_pair (g x : ι → ℝ) (h : 0 < total g) :
    form g x (center g x) =
      (∑ i, ∑ j, g i * g j * (x i - x j)^2) / (2 * total g) := by
  let c := center g x
  have hz : (∑ j, g j * (x j-c)) = 0 := sum_centered g x h
  have row (i : ι) :
      (∑ j, g i * g j * (x i-x j)^2) =
        g i * (total g * (x i-c)^2 + form g x c) := by
    calc
      (∑ j, g i * g j * (x i-x j)^2) =
          g i * (∑ j, (g j * (x i-c)^2 -
            2 * (x i-c) * (g j * (x j-c)) + g j * (x j-c)^2)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      _ = g i * (total g * (x i-c)^2 -
          2 * (x i-c) * (∑ j, g j * (x j-c)) + form g x c) := by
        simp only [total, form, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_mul, Finset.mul_sum]
      _ = _ := by rw [hz]; ring
  have hs : (∑ i, ∑ j, g i * g j * (x i - x j)^2) =
      2 * total g * form g x c := by
    simp only [row, mul_add, Finset.sum_add_distrib]
    have h₁ : (∑ i, g i * (total g * (x i-c)^2)) = total g * form g x c := by
      unfold form
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h₁, ← Finset.sum_mul]
    change total g * form g x c + total g * form g x c = _
    ring
  change form g x c = _
  rw [hs]
  field_simp [ne_of_gt h]

/-- Original star-line bounds survive exactly as bounds on aggregate mesh rows.
Each original terminal line corresponds to its whole signed reduced row. -/
theorem terminal_capacity_iff (g x F : ι → ℝ) (h : 0 < total g) :
    (∀ i, edgeFeasible (terminalFlow g x i) (F i)) ↔
    (∀ i, |∑ j, meshFlow g x i j| ≤ F i) := by
  simp only [sum_meshFlow g x h, edgeFeasible, abs_le]

end
end EnergyLib.Grid.KronStar
