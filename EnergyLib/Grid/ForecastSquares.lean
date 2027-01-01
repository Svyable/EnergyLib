-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Balance
import Mathlib.Tactic

/-!
# Where forecast error goes in balanced dispatch

Compare two dispatches at fixed directed ratings. The squared change in net
need splits into the squared residual change, the squared change in net
imports and a nonnegative correction for each arc. All terms have squared
units. Individual arc flows need not be unique.

The motivating question comes from the squared-component accounting in
OpenAI, The arithmetic tensor curve, XVIII (2026-12-30). Here the components
need not be orthogonal. The correction follows from the capacity box alone
together with balance, with no arithmetic conjecture assumed.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid

open Finset

variable {ι : Type*} [Fintype ι] {d e : ι → ℝ} {C f g : ι → ι → ℝ}

/-- Signed change from the first residual to the second. -/
def residualChange (d e : ι → ℝ) (f g : ι → ι → ℝ) (i : ι) : ℝ :=
  residual e g i - residual d f i

/-- Half the arc correction. A change of flow is weighted by the change
in the receiving node's residual relative to the sending node's. -/
def arcCorrection (d e : ι → ℝ) (f g : ι → ι → ℝ) (i j : ι) : ℝ :=
  (residualChange d e f g j - residualChange d e f g i) * (g i j - f i j)

theorem arcCorrection_nonneg (hf : Balanced d C f) (hg : Balanced e C g) (i j : ι) :
    0 ≤ arcCorrection d e f g i j := by
  unfold arcCorrection residualChange
  rcases lt_trichotomy (f i j) (g i j) with h | h | h
  · have a : residual d f j ≤ residual d f i := le_of_not_gt fun ht =>
      h.not_ge (le_trans (hg.1.2 i j) (le_of_eq (hf.2 i j ht).1.symm))
    have b : residual e g i ≤ residual e g j := le_of_not_gt fun ht =>
      h.not_ge (le_trans (le_of_eq (hg.2 j i ht).2) (hf.1.1 i j))
    exact mul_nonneg (sub_nonneg.mpr (sub_le_sub b a)) (sub_nonneg.mpr h.le)
  · rw [h, sub_self, mul_zero]
  · have a : residual e g j ≤ residual e g i := le_of_not_gt fun ht =>
      h.not_ge (le_trans (hf.1.2 i j) (le_of_eq (hg.2 i j ht).1.symm))
    have b : residual d f i ≤ residual d f j := le_of_not_gt fun ht =>
      h.not_ge (le_trans (le_of_eq (hf.2 j i ht).2) (hg.1.1 i j))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (sub_le_sub a b)) (sub_nonpos.mpr h.le)

/-- Exact accounting holds even before imposing dispatch optimality. -/
theorem forecast_square_identity (d e : ι → ℝ) (f g : ι → ι → ℝ) :
    (∑ i, (e i - d i) ^ 2) =
      (∑ i, residualChange d e f g i ^ 2) +
      (∑ i, (e i - d i - residualChange d e f g i) ^ 2) +
      2 * ∑ i, ∑ j, arcCorrection d e f g i j := by
  let r := residualChange d e f g
  have cross : (∑ i, ∑ j, arcCorrection d e f g i j) =
      ∑ i, r i * (e i - d i - r i) := by
    unfold arcCorrection
    simp only [sub_mul, sum_sub_distrib]
    rw [sum_comm (f := fun i j => residualChange d e f g j * (g i j - f i j)),
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hi : e i - d i - r i = ∑ j, ((g j i - f j i) - (g i j - f i j)) := by
      simp only [r, residualChange, residual, sum_sub_distrib]
      ring
    rw [hi, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun j _ => (mul_sub (r i) _ _).symm
  rw [cross, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  dsimp only [r]
  ring

/-- The residual and net-import responses share one forecast error budget. -/
theorem forecast_square_bound (hf : Balanced d C f) (hg : Balanced e C g) :
    (∑ i, residualChange d e f g i ^ 2) +
      (∑ i, (e i - d i - residualChange d e f g i) ^ 2) ≤
      ∑ i, (e i - d i) ^ 2 := by
  rw [forecast_square_identity d e f g]
  exact le_add_of_nonneg_right (mul_nonneg (by norm_num)
    (sum_nonneg fun i _ => sum_nonneg fun j _ => arcCorrection_nonneg hf hg i j))

/-- Equality holds precisely when every rerouted arc joins vertices with
identical residual changes. The two dispatches can still differ. -/
theorem forecast_square_eq_iff (hf : Balanced d C f) (hg : Balanced e C g) :
    (∑ i, residualChange d e f g i ^ 2) +
      (∑ i, (e i - d i - residualChange d e f g i) ^ 2) =
      (∑ i, (e i - d i) ^ 2) ↔
    ∀ i j, f i j ≠ g i j → residualChange d e f g i = residualChange d e f g j := by
  have hrow (i : ι) : 0 ≤ ∑ j, arcCorrection d e f g i j :=
    sum_nonneg fun j _ => arcCorrection_nonneg hf hg i j
  rw [forecast_square_identity d e f g, eq_comm, add_eq_left,
    mul_eq_zero, or_iff_right (by norm_num : (2 : ℝ) ≠ 0),
    sum_eq_zero_iff_of_nonneg (fun i _ => hrow i)]
  constructor
  · intro h i j hne
    have hz := (sum_eq_zero_iff_of_nonneg
      (fun k _ => arcCorrection_nonneg hf hg i k)).mp (h i (mem_univ i)) j (mem_univ j)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right
      (sub_ne_zero.mpr (Ne.symm hne)))).symm
  · intro h i _
    refine sum_eq_zero fun j _ => ?_
    unfold arcCorrection
    by_cases he : f i j = g i j
    · rw [he, sub_self, mul_zero]
    · rw [h i j he, sub_self, zero_mul]

end EnergyLib.Grid
