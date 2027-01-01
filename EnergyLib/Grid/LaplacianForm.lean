-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite terminal Laplacian energy

A symmetric nonnegative conductance table gives the finite graph-Laplacian
quadratic form. No invertibility, connectivity, network-flow or eigenvalue
hypothesis is implicit. Positive-weight edges determine the exact zero set.
Classical finite algebra; no claim of new spectral arithmetic.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace EnergyLib.Grid.LaplacianForm

variable {V : Type*} [Fintype V]

/-- Net weighted difference at a terminal. -/
def laplacian (w : V → V → ℝ) (x : V → ℝ) (i : V) : ℝ :=
  ∑ j, w i j * (x i - x j)

/-- Pairing with the weighted-difference operator. -/
def pairing (w : V → V → ℝ) (x y : V → ℝ) : ℝ :=
  ∑ i, x i * laplacian w y i

/-- A common additive potential changes no weighted differences. -/
theorem gauge_shift (w : V → V → ℝ) (x : V → ℝ) (c : ℝ) :
    laplacian w (fun i ↦ x i + c) = laplacian w x := by
  funext i
  unfold laplacian
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Bilinear Dirichlet identity, with both orientations counted. -/
theorem two_pairing_eq (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (x y : V → ℝ) :
    2 * pairing w x y =
      ∑ i, ∑ j, w i j * (x i - x j) * (y i - y j) := by
  have hpair : pairing w x y = ∑ i, ∑ j, x i * (w i j * (y i - y j)) := by
    unfold pairing laplacian
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
  have hflip : (∑ i, ∑ j, x i * (w i j * (y i - y j))) =
      ∑ i, ∑ j, x j * (w j i * (y j - y i)) := Finset.sum_comm
  calc
    2 * pairing w x y =
        (∑ i, ∑ j, x i * (w i j * (y i - y j))) +
          ∑ i, ∑ j, x j * (w j i * (y j - y i)) := by
      rw [two_mul, hpair, ← hflip]
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [← hw i j]
      ring

/-- Symmetric terminal response has reciprocal bilinear work. -/
theorem reciprocity (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (x y : V → ℝ) : pairing w x y = pairing w y x := by
  have he : (∑ i, ∑ j, w i j * (x i - x j) * (y i - y j)) =
      ∑ i, ∑ j, w i j * (y i - y j) * (x i - x j) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  linarith only [two_pairing_eq w hw x y, two_pairing_eq w hw y x, he]

/-- Quadratic Dirichlet energy is the total oriented squared drop. -/
theorem dirichlet (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i) (x : V → ℝ) :
    2 * pairing w x x = ∑ i, ∑ j, w i j * (x i - x j) ^ 2 := by
  rw [two_pairing_eq w hw]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Nonnegative symmetric conductances have nonnegative quadratic energy. -/
theorem pairing_nonneg (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (x : V → ℝ) : 0 ≤ pairing w x x := by
  have he : 0 ≤ ∑ i, ∑ j, w i j * (x i - x j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hn i j) (sq_nonneg _)
  linarith only [dirichlet w hw x, he]

/-- Zero energy precisely means equal potentials across every positive edge. -/
theorem pairing_eq_zero_iff (w : V → V → ℝ) (hw : ∀ i j, w i j = w j i)
    (hn : ∀ i j, 0 ≤ w i j) (x : V → ℝ) :
    pairing w x x = 0 ↔ ∀ i j, 0 < w i j → x i = x j := by
  classical
  let e : V → V → ℝ := fun i j ↦ w i j * (x i - x j) ^ 2
  have he (i j : V) : 0 ≤ e i j := mul_nonneg (hn i j) (sq_nonneg _)
  have hr : 2 * pairing w x x = ∑ i, ∑ j, e i j := dirichlet w hw x
  constructor
  · intro h i j hij
    have hz : (∑ i, ∑ j, e i j) = 0 := by rw [← hr, h, mul_zero]
    have hb : e i j ≤ ∑ k, e i k :=
      Finset.single_le_sum (fun k _ ↦ he i k) (Finset.mem_univ j)
    have hc : (∑ k, e i k) ≤ ∑ t, ∑ k, e t k :=
      Finset.single_le_sum (fun t _ ↦ Finset.sum_nonneg fun k _ ↦ he t k)
        (Finset.mem_univ i)
    rw [hz] at hc
    have hd : e i j ≤ 0 := hb.trans hc
    by_contra hne
    have hp : 0 < e i j := mul_pos hij (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
    exact (not_lt_of_ge hd) hp
  · intro h
    have hz : (∑ i, ∑ j, e i j) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      apply Finset.sum_eq_zero
      intro j _
      by_cases hp : 0 < w i j
      · simp [e, h i j hp]
      · have hw0 : w i j = 0 := le_antisymm (le_of_not_gt hp) (hn i j)
        simp [e, hw0]
    linarith only [hr, hz]

/-- Two unit-weight terminals with potentials 0 and 2 have energy 4. -/
theorem two_terminal_energy :
    pairing (fun _ _ : Fin 2 ↦ 1) (fun i ↦ 2 * (i.val : ℝ))
      (fun i ↦ 2 * (i.val : ℝ)) = 4 := by
  norm_num [pairing, laplacian, Fin.sum_univ_two]

/-- Zero conductances permit arbitrary distinct terminal potentials at zero energy. -/
theorem isolated_zero_energy :
    pairing (fun _ _ : Fin 2 ↦ 0) (fun i ↦ (i.val : ℝ))
      (fun i ↦ (i.val : ℝ)) = 0 := by
  simp [pairing, laplacian]

end EnergyLib.Grid.LaplacianForm
