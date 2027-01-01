-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Weighted dissipation under finite averaging

An ideal diffusion step has supplied nonnegative rows summing to one and nonnegative
stationary weights. The weighted mean is conserved, and the exact squared-energy loss
is a sum of pairwise squared differences within each row. Zero stationary weights are
allowed. This is not an AC power-flow model or a physical energy-generation claim.

Inspired by the positive pairing, spectral and decomposition perspectives of the
arithmetic tensor curve papers II, IV and XVIII; the finite-sum proof is elementary
and independent of their arithmetic or analytic claims.
-/

@[expose] public section

namespace EnergyLib.Grid.Diffusion

open Finset

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- The prescribed row-weighted average at a vertex. -/
def average (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, P i j * x j

/-- Weighted total of a supplied observable. -/
def weightedTotal (π : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, π i * x i

/-- Weighted squared magnitude. With fixed mean and mass its change is the
same as the change of the centered quadratic objective. -/
def energy (π : ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, π i * x i ^ 2

/-- Ordered within-row pairwise spread. The factor one-half is kept outside. -/
def rowSpread (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, ∑ k, P i j * P i k * (x j - x k) ^ 2

/-- Stationary row weights conserve every weighted observable total. -/
theorem weighted_conservation (P : ι → ι → ℝ) (π x : ι → ℝ)
    (hs : ∀ j, ∑ i, π i * P i j = π j) :
    weightedTotal π (average P x) = weightedTotal π x := by
  unfold weightedTotal average
  calc
    (∑ i, π i * ∑ j, P i j * x j) =
        ∑ i, ∑ j, (π i * P i j) * x j := by
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by ring
    _ = ∑ j, ∑ i, (π i * P i j) * x j := sum_comm
    _ = _ := by simp_rw [← sum_mul, hs]

/-- An exact one-row Jensen deficit, requiring only row mass one. -/
theorem row_identity (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι)
    (hr : ∑ j, P i j = 1) :
    (∑ j, P i j * x j ^ 2) - average P x i ^ 2 = (1 / 2) * rowSpread P x i := by
  have hA : (∑ j, ∑ k, (P i j * x j ^ 2) * P i k) =
      ∑ j, P i j * x j ^ 2 := by
    simp_rw [← mul_sum, hr, mul_one]
  have hB : (∑ j, ∑ k, P i j * (P i k * x k ^ 2)) =
      ∑ k, P i k * x k ^ 2 := by
    simp_rw [← mul_sum, ← sum_mul, hr, one_mul]
  have hC : (∑ j, ∑ k, 2 * ((P i j * x j) * (P i k * x k))) =
      2 * average P x i ^ 2 := by
    calc
      (∑ j, ∑ k, 2 * ((P i j * x j) * (P i k * x k))) =
          ∑ j, 2 * ∑ k, (P i j * x j) * (P i k * x k) :=
        sum_congr rfl fun j _ => by rw [mul_sum]
      _ = 2 * ∑ j, ∑ k, (P i j * x j) * (P i k * x k) :=
        by rw [mul_sum]
      _ = _ := by rw [average, pow_two, sum_mul_sum]
  have hexpand : rowSpread P x i =
      2 * (∑ j, P i j * x j ^ 2) - 2 * average P x i ^ 2 := by
    unfold rowSpread
    calc
      _ = ∑ j, ∑ k, ((P i j * x j ^ 2) * P i k +
          P i j * (P i k * x k ^ 2) - 2 * ((P i j * x j) * (P i k * x k))) := by
        exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
      _ = _ := by
        simp only [sum_sub_distrib, sum_add_distrib, hA, hB, hC]
        ring
  linarith only [hexpand]

/-- Nonnegative rows make the pairwise spread nonnegative. -/
theorem rowSpread_nonneg (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι)
    (hp : ∀ j, 0 ≤ P i j) : 0 ≤ rowSpread P x i :=
  sum_nonneg fun j _ => sum_nonneg fun k _ =>
    mul_nonneg (mul_nonneg (hp j) (hp k)) (sq_nonneg _)

/-- The row loses no quadratic energy exactly when all its positive-weight inputs agree. -/
theorem rowSpread_zero_iff (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι)
    (hp : ∀ j, 0 ≤ P i j) :
    rowSpread P x i = 0 ↔ ∀ j k, 0 < P i j → 0 < P i k → x j = x k := by
  constructor
  · intro h j k hj hk
    have hr := (sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ univ) => sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hp a) (hp b)) (sq_nonneg (x a - x b)))).mp
      h j (mem_univ j)
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ univ) =>
        mul_nonneg (mul_nonneg (hp j) (hp b)) (sq_nonneg (x j - x b)))).mp
      hr k (mem_univ k)
    have hsq := (mul_eq_zero.mp hz).resolve_left (mul_pos hj hk).ne'
    rw [pow_two] at hsq
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsq).elim id id)
  · intro h
    unfold rowSpread
    refine sum_eq_zero fun j _ => sum_eq_zero fun k _ => ?_
    rcases (hp j).eq_or_lt with hj | hj
    · rw [← hj, zero_mul, zero_mul]
    · rcases (hp k).eq_or_lt with hk | hk
      · rw [← hk, mul_zero, zero_mul]
      · rw [h j k hj hk, sub_self]
        norm_num

/-- The exact weighted loss of squared magnitude after one stationary averaging step. -/
theorem energy_dissipation (P : ι → ι → ℝ) (π x : ι → ℝ)
    (hr : ∀ i, ∑ j, P i j = 1) (hs : ∀ j, ∑ i, π i * P i j = π j) :
    energy π x - energy π (average P x) =
      (1 / 2) * ∑ i, π i * rowSpread P x i := by
  have hstat := weighted_conservation P π (fun j => x j ^ 2) hs
  change (∑ i, π i * ∑ j, P i j * x j ^ 2) = ∑ j, π j * x j ^ 2 at hstat
  unfold energy
  calc
    _ = ∑ i, π i * ((∑ j, P i j * x j ^ 2) - average P x i ^ 2) := by
      simp only [mul_sub, sum_sub_distrib, hstat]
    _ = ∑ i, π i * ((1 / 2) * rowSpread P x i) := by
      exact sum_congr rfl fun i _ => by rw [row_identity P x i (hr i)]
    _ = _ := by
      rw [mul_sum]
      exact sum_congr rfl fun i _ => by ring

/-- In particular the squared-energy objective cannot increase. -/
theorem energy_nonincrease (P : ι → ι → ℝ) (π x : ι → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hw : ∀ i, 0 ≤ π i)
    (hr : ∀ i, ∑ j, P i j = 1) (hs : ∀ j, ∑ i, π i * P i j = π j) :
    energy π (average P x) ≤ energy π x := by
  have h := energy_dissipation P π x hr hs
  have hn : 0 ≤ (1 / 2 : ℝ) * ∑ i, π i * rowSpread P x i :=
    mul_nonneg (by norm_num) (sum_nonneg fun i _ =>
      mul_nonneg (hw i) (rowSpread_nonneg P x i (hp i)))
  linarith only [h, hn]

/-- Sharp zero-loss criterion, restricted to triples carrying positive weight. -/
theorem energy_eq_iff (P : ι → ι → ℝ) (π x : ι → ℝ)
    (hp : ∀ i j, 0 ≤ P i j) (hw : ∀ i, 0 ≤ π i)
    (hr : ∀ i, ∑ j, P i j = 1) (hs : ∀ j, ∑ i, π i * P i j = π j) :
    energy π (average P x) = energy π x ↔
      ∀ i j k, 0 < π i → 0 < P i j → 0 < P i k → x j = x k := by
  have hd := energy_dissipation P π x hr hs
  constructor
  · intro h i j k hi hj hk
    have hz : (∑ a, π a * rowSpread P x a) = 0 := by linarith only [hd, h]
    have hterm := (sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ univ) =>
      mul_nonneg (hw a) (rowSpread_nonneg P x a (hp a)))).mp hz i (mem_univ i)
    have hrow := (mul_eq_zero.mp hterm).resolve_left hi.ne'
    exact (rowSpread_zero_iff P x i (hp i)).mp hrow j k hj hk
  · intro h
    have hz : (∑ a, π a * rowSpread P x a) = 0 := by
      refine sum_eq_zero fun i _ => ?_
      rcases (hw i).eq_or_lt with hi | hi
      · rw [← hi, zero_mul]
      · rw [(rowSpread_zero_iff P x i (hp i)).mpr
          (fun j k hj hk => h i j k hi hj hk), mul_zero]
    linarith only [hd, hz]

/-- Uniform two-state diffusion of (0,2) has exact energy loss two. -/
theorem two_state_control :
    let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2
    let P : Fin 2 → Fin 2 → ℝ := fun _ _ => 1 / 2
    let π : Fin 2 → ℝ := fun _ => 1
    weightedTotal π (average P x) = weightedTotal π x ∧
      energy π x = 4 ∧ energy π (average P x) = 2 := by
  norm_num [weightedTotal, energy, average, Fin.sum_univ_two]

/-- Row stochasticity without stationarity does not imply weighted energy decrease. -/
theorem nonstationary_control :
    let x : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2
    let P : Fin 2 → Fin 2 → ℝ := fun _ j => if j = 0 then 0 else 1
    let π : Fin 2 → ℝ := fun _ => 1
    (∀ i, ∑ j, P i j = 1) ∧ energy π x = 4 ∧ energy π (average P x) = 8 := by
  norm_num [energy, average, Fin.sum_univ_two]

end

end EnergyLib.Grid.Diffusion
