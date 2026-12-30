-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Balance
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

/-!
# Equalizing residual needs on a directed network

Minimize the sum of squared nodal residuals over the box of dispatches.
If a node has a strictly lower residual than a neighbour, sending a little
more to that neighbour or cancelling part of the opposite flow would lower
the objective. Both margins must therefore be exhausted at every minimum.
Capacities may vanish. The proof needs neither connectivity nor positive
net demand, and it allows the empty network.
-/

@[expose] public section
namespace EnergyLib.Grid

open Finset

noncomputable section

variable {ι : Type*}

/-- Add a signed increment to one directed flow. -/
def adjust [DecidableEq ι] (f : ι → ι → ℝ) (i j : ι) (x : ℝ) (a b : ι) : ℝ :=
  f a b + if a = i ∧ b = j then x else 0

theorem adjust_box [DecidableEq ι] {C f : ι → ι → ℝ} (hf : Box C f)
    (i j : ι) (x : ℝ) (hx : 0 ≤ f i j + x ∧ f i j + x ≤ C i j) :
    Box C (adjust f i j x) := by
  have bound (a b : ι) : 0 ≤ adjust f i j x a b ∧ adjust f i j x a b ≤ C a b := by
    unfold adjust
    by_cases h : a = i ∧ b = j
    · rw [ite_eq_left h, h.1, h.2]
      exact hx
    · rw [ite_eq_right h, add_zero]
      exact ⟨hf.1 a b, hf.2 a b⟩
  exact ⟨fun a b => (bound a b).1, fun a b => (bound a b).2⟩

variable [Fintype ι]

/-- Auxiliary quadratic objective, measured in squared power units. -/
def quadratic (d : ι → ℝ) (f : ι → ι → ℝ) : ℝ :=
  ∑ a, (residual d f a) ^ 2

theorem continuous_quadratic (d : ι → ℝ) : Continuous (quadratic d) := by
  unfold quadratic residual
  fun_prop

/-- Compactness gives a minimizer even when some intervals collapse to points. -/
theorem exists_quadratic_min (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    ∃ f, Box C f ∧ ∀ g, Box C g → quadratic d f ≤ quadratic d g := by
  have hne : (Set.Icc (0 : ι → ι → ℝ) C).Nonempty := ⟨0, le_rfl, hC⟩
  obtain ⟨f, hf, hm⟩ := isCompact_Icc.exists_isMinOn hne (continuous_quadratic d).continuousOn
  exact ⟨f, hf, isMinOn_iff.mp hm⟩

variable [DecidableEq ι]

/-- Only the sending and receiving nodes change, with opposite signs. -/
theorem residual_adjust (d : ι → ℝ) (f : ι → ι → ℝ) (i j : ι) (x : ℝ) (a : ι) :
    residual d (adjust f i j x) a =
      residual d f a + (if a = i then x else 0) - (if a = j then x else 0) := by
  have row : (∑ b, if a = i ∧ b = j then x else 0) = if a = i then x else 0 := by
    by_cases h : a = i <;> simp [h]
  have col : (∑ b, if b = i ∧ a = j then x else 0) = if a = j then x else 0 := by
    by_cases h : a = j <;> simp [h]
  simp only [residual, adjust, sum_sub_distrib, sum_add_distrib, row, col]
  ring

/-- Exact objective change along a non-loop edge, valid for either sign. -/
theorem quadratic_adjust (d : ι → ℝ) (f : ι → ι → ℝ) {i j : ι} (hij : i ≠ j) (x : ℝ) :
    quadratic d (adjust f i j x) - quadratic d f =
      2 * x * (x + residual d f i - residual d f j) := by
  have term (a : ι) :
      (residual d (adjust f i j x) a) ^ 2 - (residual d f a) ^ 2 =
        (if a = i then 2 * residual d f i * x + x ^ 2 else 0) +
        (if a = j then -2 * residual d f j * x + x ^ 2 else 0) := by
    rw [residual_adjust]
    by_cases ha : a = i
    · subst a
      simp only [ite_eq_left rfl, ite_eq_right hij]
      ring
    · by_cases hb : a = j
      · subst a
        simp only [ite_eq_right hij.symm, ite_eq_left rfl]
        ring
      · simp only [ite_eq_right ha, ite_eq_right hb]
        ring
  unfold quadratic
  rw [← sum_sub_distrib]
  simp only [term, sum_add_distrib, sum_ite_eq', mem_univ, if_true]
  ring

/-- Every quadratic minimizer saturates all edges from lower to higher
residual needs and sends zero in the opposite direction. -/
theorem balanced_of_quadratic_min (d : ι → ℝ) {C f : ι → ι → ℝ} (hf : Box C f)
    (hm : ∀ g, Box C g → quadratic d f ≤ quadratic d g) :
    Balanced d C f := by
  have step (i j : ι) (hne : i ≠ j) (x : ℝ)
      (hx : 0 ≤ f i j + x ∧ f i j + x ≤ C i j) :
      0 ≤ x * (x + residual d f i - residual d f j) := by
    have h := sub_nonneg.mpr (hm _ (adjust_box hf i j x hx))
    rw [quadratic_adjust d f hne x] at h
    linarith
  refine ⟨hf, ?_⟩
  intro i j h
  have hne : i ≠ j := fun he => (ne_of_lt h) (congrArg (residual d f) he)
  have gap : 0 < (residual d f j - residual d f i) / 2 := by linarith
  have h0 : 0 ≤ f i j := hf.1 i j
  have h1 : 0 ≤ f j i := hf.1 j i
  constructor
  · by_contra he
    have slack := sub_pos.mpr (lt_of_le_of_ne (hf.2 i j) he)
    let x := min (C i j - f i j) ((residual d f j - residual d f i) / 2)
    have hx : 0 < x := lt_min slack gap
    have hx₁ : x ≤ C i j - f i j := min_le_left _ _
    have hx₂ : x ≤ (residual d f j - residual d f i) / 2 := min_le_right _ _
    have bad := step i j hne x ⟨add_nonneg h0 hx.le, by linarith⟩
    exact (not_lt.mpr bad) (mul_neg_of_pos_of_neg hx (by linarith))
  · by_contra he
    have slack := lt_of_le_of_ne h1 (Ne.symm he)
    let x := min (f j i) ((residual d f j - residual d f i) / 2)
    have hx : 0 < x := lt_min slack gap
    have hx₁ : x ≤ f j i := min_le_left _ _
    have hx₂ : x ≤ (residual d f j - residual d f i) / 2 := min_le_right _ _
    have bad := step j i hne.symm (-x) ⟨by linarith, by linarith [hf.2 j i]⟩
    exact (not_lt.mpr bad) (mul_neg_of_neg_of_pos (neg_neg_of_pos hx) (by linarith))

theorem exists_balanced (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    ∃ f, Balanced d C f := by
  obtain ⟨f, hf, hm⟩ := exists_quadratic_min d C hC
  exact ⟨f, balanced_of_quadratic_min d hf hm⟩

end
end EnergyLib.Grid
