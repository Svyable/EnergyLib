-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Trace and squared-moment bounds for supplied mode weights

The input is a family of real numbers. The intended spectral interpretation
requires a separate identification with actual eigenvalues or nonnegative
mode weights; these statements make neither assumption nor assertion.
Classical Cauchy–Schwarz and finite moment algebra.
-/

@[expose] public noncomputable section

open scoped BigOperators

namespace EnergyLib.Grid.SpectralMoments

variable {I : Type*} [Fintype I]

/-- Total supplied mode weight. -/
def total (μ : I → ℝ) : ℝ := ∑ i, μ i

/-- Sum of squared supplied weights. -/
def squareTotal (μ : I → ℝ) : ℝ := ∑ i, (μ i) ^ 2

/-- Cauchy–Schwarz bounds the squared total by count times squared moment. -/
theorem total_sq_le (μ : I → ℝ) :
    total μ ^ 2 ≤ (Fintype.card I : ℝ) * squareTotal μ := by
  simpa [total, squareTotal] using
    (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) (Finset.univ : Finset I) (fun _ ↦ 1) μ)

/-- Exact centered sum of squares, without division or a nonempty assumption. -/
theorem centered_sum (μ : I → ℝ) :
    (∑ i, ((Fintype.card I : ℝ) * μ i - total μ) ^ 2) =
      (Fintype.card I : ℝ) * ((Fintype.card I : ℝ) * squareTotal μ - total μ ^ 2) := by
  let N : ℝ := Fintype.card I
  let S := total μ
  change (∑ i, (N * μ i - S) ^ 2) = N * (N * squareTotal μ - S ^ 2)
  calc
    (∑ i, (N * μ i - S) ^ 2) =
        ∑ i, (N ^ 2 * (μ i) ^ 2 - (2 * N * S) * μ i + S ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = N ^ 2 * squareTotal μ - (2 * N * S) * S + N * S ^ 2 := by
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum]
      simp [total, squareTotal, S, N, Finset.sum_const, nsmul_eq_mul]
    _ = _ := by ring

/-- Equality in the count bound is exactly constant mode weight, including the empty family. -/
theorem total_sq_eq_iff (μ : I → ℝ) :
    total μ ^ 2 = (Fintype.card I : ℝ) * squareTotal μ ↔ ∀ i j, μ i = μ j := by
  classical
  constructor
  · intro h i j
    let N : ℝ := Fintype.card I
    have hN : 0 < N := by
      change 0 < (Fintype.card I : ℝ)
      exact (Nat.cast_pos' (α := ℝ)).mpr (Fintype.card_pos_iff.mpr ⟨i⟩)
    have hz : (∑ k, (N * μ k - total μ) ^ 2) = 0 := by
      rw [show (∑ k, (N * μ k - total μ) ^ 2) =
        N * (N * squareTotal μ - total μ ^ 2) from centered_sum μ]
      have hx : N * squareTotal μ = total μ ^ 2 := h.symm
      rw [hx, sub_self, mul_zero]
    have hall (k : I) : N * μ k = total μ := by
      have hle : (N * μ k - total μ) ^ 2 ≤ ∑ t, (N * μ t - total μ) ^ 2 :=
        Finset.single_le_sum (f := fun t : I ↦ (N * μ t - total μ) ^ 2)
          (fun t _ ↦ sq_nonneg (N * μ t - total μ)) (Finset.mem_univ k)
      rw [hz] at hle
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    exact mul_left_cancel₀ hN.ne' ((hall i).trans (hall j).symm)
  · intro h
    by_cases hn : Nonempty I
    · obtain ⟨i⟩ := hn
      have hf : μ = fun _ ↦ μ i := funext fun j ↦ h j i
      rw [hf]
      simp only [total, squareTotal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    · have hc : Fintype.card I = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hn)
      have hu : (Finset.univ : Finset I) = ∅ :=
        Finset.card_eq_zero.mp (by rw [Finset.card_univ, hc])
      simp [total, squareTotal, hu]

/-- A single coordinate obeys the sharp finite count/moment bound.
It holds for every coordinate, not just a maximum or a nonnegative weight. -/
theorem coordinate_deviation_sq_le (μ : I → ℝ) (i : I) :
    ((Fintype.card I : ℝ) * μ i - total μ) ^ 2 ≤
      ((Fintype.card I : ℝ) - 1) *
        ((Fintype.card I : ℝ) * squareTotal μ - total μ ^ 2) := by
  classical
  let e := (Finset.univ : Finset I).erase i
  let N : ℝ := Fintype.card I
  have hN : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hc : (e.card : ℝ) = N - 1 := by
    dsimp [e, N]
    rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Nat.cast_sub hN]
    simp
  have hsum : (∑ j ∈ e, μ j) = total μ - μ i := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) μ (Finset.mem_univ i)
    change (∑ j ∈ e, μ j) + μ i = total μ at h
    linarith only [h]
  have hsq : (∑ j ∈ e, (μ j) ^ 2) = squareTotal μ - (μ i) ^ 2 := by
    have h := Finset.sum_erase_add (Finset.univ : Finset I) (fun j ↦ (μ j) ^ 2)
      (Finset.mem_univ i)
    change (∑ j ∈ e, (μ j) ^ 2) + (μ i) ^ 2 = squareTotal μ at h
    linarith only [h]
  have hcs : (∑ j ∈ e, μ j) ^ 2 ≤ (e.card : ℝ) * ∑ j ∈ e, (μ j) ^ 2 := by
    simpa using
      (Finset.sum_mul_sq_le_sq_mul_sq (R := ℝ) e (fun _ ↦ 1) μ)
  rw [hc, hsum, hsq] at hcs
  have hpos : 0 ≤ N := by positivity
  have hbound := mul_nonneg hpos (sub_nonneg.mpr hcs)
  change (N * μ i - total μ) ^ 2 ≤ (N - 1) * (N * squareTotal μ - total μ ^ 2)
  have he :
      (N - 1) * (N * squareTotal μ - total μ ^ 2) - (N * μ i - total μ) ^ 2 =
        N * ((N - 1) * (squareTotal μ - (μ i) ^ 2) - (total μ - μ i) ^ 2) := by
    ring
  rw [← he] at hbound
  exact sub_nonneg.mp hbound

/-- A positive squared moment gives the effective-rank bound. -/
theorem effective_rank_le (μ : I → ℝ) (hQ : 0 < squareTotal μ) :
    total μ ^ 2 / squareTotal μ ≤ (Fintype.card I : ℝ) :=
  (div_le_iff₀ hQ).2 (total_sq_le μ)

/-- Nonuniform nonnegative values (3,1,1) attain the coordinate bound. -/
theorem sharp_three_mode :
    let μ : Fin 3 → ℝ := fun i ↦ if i = 0 then 3 else 1
    ((Fintype.card (Fin 3) : ℝ) * μ 0 - total μ) ^ 2 = 16 ∧
      ((Fintype.card (Fin 3) : ℝ) - 1) *
        ((Fintype.card (Fin 3) : ℝ) * squareTotal μ - total μ ^ 2) = 16 := by
  norm_num [total, squareTotal, Fin.sum_univ_three]

/-- A uniform positive family attains the full count bound. -/
theorem uniform_effective_rank :
    total (fun _ : Fin 3 ↦ 2) ^ 2 / squareTotal (fun _ : Fin 3 ↦ 2) = 3 := by
  norm_num [total, squareTotal, Fin.sum_univ_three]

end EnergyLib.Grid.SpectralMoments
