-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission

/-!
# Gauge-independent line-flow error

Two phase readings share an arbitrary additive bias and have independent
bounded additive errors. This is the native linearized lossless DC proxy,
not AC power flow or a physical grid-safety certificate. Distinct terminals
(or two truly independent readings) are required for sharp attainment.
An identical reading subtracted from itself instead has zero error.

Inspired by translation cancellation and exact transfer certificates in the
arithmetic tensor papers VIII, X and XI; the following is elementary real
algebra, with no number-theoretic premise or external code.
-/

@[expose] public noncomputable section

namespace EnergyLib.Grid.GaugeSensor
open EnergyLib.Foundations.Transmission

/-- A shared arbitrary bias cancels from the native line-flow formula. -/
theorem common_bias (w x y b : ℝ) :
    dcLineFlow w (x + b) (y + b) = dcLineFlow w x y := by
  unfold dcLineFlow
  ring

/-- Exact signed error, with independent endpoint errors. -/
theorem signed_error (w x y b e f : ℝ) :
    dcLineFlow w (x + b + e) (y + b + f) - dcLineFlow w x y = w * (e - f) := by
  unfold dcLineFlow
  ring

/-- The sharp independent reading error radius for nonnegative susceptance. -/
theorem error_bound (w x y b e f p q : ℝ) (hw : 0 ≤ w)
    (he : |e| ≤ p) (hf : |f| ≤ q) :
    |dcLineFlow w (x + b + e) (y + b + f) - dcLineFlow w x y| ≤ w * (p + q) := by
  rw [signed_error, abs_mul, abs_of_nonneg hw]
  apply mul_le_mul_of_nonneg_left _ hw
  rw [abs_le] at he hf ⊢
  constructor <;> linarith [he.1, he.2, hf.1, hf.2]

/-- Opposite errors at their permitted endpoints attain the upper signed error. -/
theorem upper_corner (w x y b p q : ℝ) :
    dcLineFlow w (x + b + p) (y + b - q) =
      dcLineFlow w x y + w * (p + q) := by
  unfold dcLineFlow
  ring

/-- Reversing the two error signs attains the lower signed error. -/
theorem lower_corner (w x y b p q : ℝ) :
    dcLineFlow w (x + b - p) (y + b + q) =
      dcLineFlow w x y - w * (p + q) := by
  unfold dcLineFlow
  ring

/-- The absolute error bound is attained for every nonnegative choice of
susceptance and error radii. -/
theorem error_attains (w x y b p q : ℝ) (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    ∃ e f : ℝ, |e| ≤ p ∧ |f| ≤ q ∧
      |dcLineFlow w (x + b + e) (y + b + f) - dcLineFlow w x y| = w * (p + q) := by
  refine ⟨p, -q, ?_, ?_, ?_⟩
  · simp [abs_of_nonneg hp]
  · simp [abs_of_nonneg hq]
  · rw [signed_error]
    rw [show p - -q = p + q by ring]
    exact abs_of_nonneg (mul_nonneg hw (add_nonneg hp hq))

/-- Exact robust feasibility of the measured edge over the independent error
box. Shared bias is arbitrary, so it does not enter the required capacity.
The smaller one-sided margin is the absolute nominal flow plus the radius. -/
theorem robust_edge_iff (w x y b p q cap : ℝ)
    (hw : 0 ≤ w) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (∀ e f : ℝ, |e| ≤ p → |f| ≤ q →
      edgeFeasible (dcLineFlow w (x + b + e) (y + b + f)) cap) ↔
      |dcLineFlow w x y| + w * (p + q) ≤ cap := by
  constructor
  · intro h
    have hu := h p (-q) (by simp [abs_of_nonneg hp]) (by simp [abs_of_nonneg hq])
    have hl := h (-p) q (by simp [abs_of_nonneg hp]) (by simp [abs_of_nonneg hq])
    rw [← sub_eq_add_neg (y + b) q, upper_corner] at hu
    rw [← sub_eq_add_neg (x + b) p, lower_corner] at hl
    rcases le_total 0 (dcLineFlow w x y) with hs | hs
    · rw [abs_of_nonneg hs]
      exact hu.2
    · rw [abs_of_nonpos hs]
      linarith [hl.1]
  · intro h e f he hf
    have ht : |dcLineFlow w x y| ≤ cap - w * (p + q) := by linarith
    have ht' := abs_le.mp ht
    have hd := abs_le.mp (error_bound w x y b e f p q hw he hf)
    unfold edgeFeasible
    constructor <;> linarith [ht'.1, ht'.2, hd.1, hd.2]

/-- Distinct biases need not cancel, even with no individual errors. -/
theorem separate_bias_control :
    dcLineFlow 2 (3 + 5) (1 + 4) ≠ dcLineFlow 2 3 1 := by
  norm_num [dcLineFlow]

/-- A nominal flow of four and radii one and two require capacity ten. -/
theorem exact_capacity_control :
    (∀ e f : ℝ, |e| ≤ 1 → |f| ≤ 2 →
      edgeFeasible (dcLineFlow 2 (3 + 100 + e) (1 + 100 + f)) 10) ∧
    ¬ (∀ e f : ℝ, |e| ≤ 1 → |f| ≤ 2 →
      edgeFeasible (dcLineFlow 2 (3 + 100 + e) (1 + 100 + f)) 9) := by
  constructor
  · apply (robust_edge_iff 2 3 1 100 1 2 10 (by norm_num) (by norm_num) (by norm_num)).mpr
    norm_num [dcLineFlow]
  · intro h
    have bad := (robust_edge_iff 2 3 1 100 1 2 9
      (by norm_num) (by norm_num) (by norm_num)).mp h
    norm_num [dcLineFlow] at bad

end EnergyLib.Grid.GaugeSensor
