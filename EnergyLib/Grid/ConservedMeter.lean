-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Balance
import Mathlib.Tactic

/-!
# Tight error bounds from a conserved meter total

If signed meter errors sum to zero, a selected meter's error can be at most
its own tolerance and the entire compensating tolerance of all other meters.
The sharp witness spreads the compensating error proportionally across the
other tolerances. This is a deterministic finite balance model; exact total
knowledge, independent attainable box errors, and common units are explicit
assumptions, not empirical meter guarantees. Motivated by affine-cancellation
and local-condition mechanisms, without importing arithmetic conjectures.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.ConservedMeter

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Total tolerance of every meter except the selected one. -/
def otherTolerance (ε : ι → ℝ) (i : ι) : ℝ := ∑ j ∈ univ.erase i, ε j

/-- Exact best possible absolute bound imposed by the error box and known total. -/
def sharpTolerance (ε : ι → ℝ) (i : ι) : ℝ := min (ε i) (otherTolerance ε i)

/-- Known total balance bounds every coordinate by the sum of other tolerances. -/
theorem abs_error_le (ε e : ι → ℝ) (hb : ∑ j, e j = 0)
    (he : ∀ j, |e j| ≤ ε j) (i : ι) : |e i| ≤ sharpTolerance ε i := by
  have hsum := sum_erase_add univ e (mem_univ i)
  rw [hb] at hsum
  have hu : (∑ j ∈ univ.erase i, e j) ≤ otherTolerance ε i :=
    sum_le_sum fun j _ => (abs_le.mp (he j)).2
  have hl : (∑ j ∈ univ.erase i, -ε j) ≤ ∑ j ∈ univ.erase i, e j :=
    sum_le_sum fun j _ => (abs_le.mp (he j)).1
  rw [sum_neg_distrib] at hl
  unfold otherTolerance at hu
  unfold sharpTolerance otherTolerance
  exact le_min (he i) (abs_le.mpr ⟨by linarith only [hsum, hu], by linarith only [hsum, hl]⟩)

/-- The coordinate bound is attained by an admissible error vector with total zero. -/
theorem abs_error_attained (ε : ι → ℝ) (hε : ∀ j, 0 ≤ ε j) (i : ι) :
    ∃ e : ι → ℝ, (∑ j, e j = 0) ∧ (∀ j, |e j| ≤ ε j) ∧
      e i = sharpTolerance ε i := by
  let S := otherTolerance ε i
  let c := sharpTolerance ε i
  have hS : 0 ≤ S := sum_nonneg fun j _ => hε j
  have hc : 0 ≤ c := le_min (hε i) hS
  have hci : c ≤ ε i := min_le_left _ _
  have hcS : c ≤ S := min_le_right _ _
  by_cases hzero : S = 0
  · have hc0 : c = 0 := le_antisymm (hzero ▸ hcS) hc
    exact ⟨0, by simp, by simpa using hε, by simpa using hc0.symm⟩
  · have hSp : 0 < S := lt_of_le_of_ne hS (Ne.symm hzero)
    have hq : 0 ≤ c / S := div_nonneg hc hS
    have hq1 : c / S ≤ 1 := (div_le_iff₀ hSp).2 (by simpa using hcS)
    let e : ι → ℝ := fun j => if j = i then c else -(c / S) * ε j
    have hei : e i = c := by simp [e]
    have hsum : (∑ j ∈ univ.erase i, e j) = -(c / S) * S := by
      calc
        _ = ∑ j ∈ univ.erase i, -(c / S) * ε j := by
          apply sum_congr rfl
          intro j hj
          simp only [e, ite_eq_right (mem_erase.mp hj).1]
        _ = _ := by rw [← mul_sum]; rfl
    refine ⟨e, ?_, ?_, hei⟩
    · rw [← sum_erase_add univ e (mem_univ i), hsum, hei]
      rw [neg_mul, div_mul_cancel₀ _ hzero, neg_add_cancel]
    · intro j
      by_cases hj : j = i
      · subst j
        rw [hei, abs_of_nonneg hc]
        exact hci
      · rw [show e j = -(c / S) * ε j by simp [e, hj]]
        have hnonpos : -(c / S) * ε j ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq) (hε j)
        rw [abs_of_nonpos hnonpos, neg_mul, neg_neg]
        simpa using mul_le_mul_of_nonneg_right hq1 (hε j)

omit [Fintype ι] [DecidableEq ι] in
/-- Without exact total knowledge the own-meter tolerance is always attainable. -/
theorem unconstrained_attained (ε : ι → ℝ) (hε : ∀ j, 0 ≤ ε j) (i : ι) :
    ∃ e : ι → ℝ, (∀ j, |e j| ≤ ε j) ∧ e i = ε i :=
  ⟨ε, fun j => by rw [abs_of_nonneg (hε j)], rfl⟩

end EnergyLib.Grid.ConservedMeter
