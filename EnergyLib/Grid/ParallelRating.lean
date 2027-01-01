-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Data.Fin.VecNotation

/-!
# Parallel line ratings at one common phase drop

Finite positive line susceptances share the same phase difference in the
linearized lossless DC proxy. Their common feasible angle interval is controlled
by the smallest rating-to-susceptance ratio. Independent transport arcs can
therefore overstate the compatible aggregate transfer. No AC power-flow,
stability or equipment-safety conclusion is asserted.
-/

@[expose] public noncomputable section

namespace EnergyLib.Grid

open EnergyLib.Foundations.Transmission
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The largest common absolute phase difference permitted by the line ratings. -/
def parallelDropLimit (g F : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ F i / g i

/-- All parallel edges obey their signed native line ratings at one phase drop. -/
def ParallelFeasible (g F : ι → ℝ) (d : ℝ) : Prop :=
  ∀ i, edgeFeasible (dcLineFlow (g i) d 0) (F i)

/-- Aggregate signed transfer at the shared phase drop. -/
def parallelTransfer (g : ι → ℝ) (d : ℝ) : ℝ :=
  ∑ i, dcLineFlow (g i) d 0

/-- Compatible aggregate transfer rating. -/
def parallelRating (g F : ι → ℝ) : ℝ :=
  (∑ i, g i) * parallelDropLimit g F

/-- Each individual ratio is an upper bound on the common drop limit. -/
theorem parallelDropLimit_le (g F : ι → ℝ) (i : ι) :
    parallelDropLimit g F ≤ F i / g i :=
  Finset.inf'_le (fun j ↦ F j / g j) (Finset.mem_univ i)

/-- Nonnegative ratings and positive susceptances give a nonnegative interval. -/
theorem parallelDropLimit_nonneg (g F : ι → ℝ) (hg : ∀ i, 0 < g i)
    (hF : ∀ i, 0 ≤ F i) : 0 ≤ parallelDropLimit g F := by
  unfold parallelDropLimit
  exact Finset.le_inf' _ _ fun i _ ↦ div_nonneg (hF i) (hg i).le

/-- A bottleneck line realizes the smallest ratio, including zero ratings. -/
theorem parallelDropLimit_attained (g F : ι → ℝ) :
    ∃ i, parallelDropLimit g F = F i / g i := by
  have h : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ F i / g i) ≤
      parallelDropLimit g F := le_rfl
  obtain ⟨i, _, hi⟩ := (Finset.inf'_le_iff Finset.univ_nonempty).1 h
  exact ⟨i, le_antisymm (parallelDropLimit_le g F i) hi⟩

/-- One native signed rating becomes an absolute phase-difference bound. -/
theorem parallel_line_iff (g F d : ℝ) (hg : 0 < g) :
    edgeFeasible (dcLineFlow g d 0) F ↔ |d| ≤ F / g := by
  unfold edgeFeasible dcLineFlow
  rw [sub_zero, ← abs_le, abs_mul, abs_of_pos hg, le_div_iff₀ hg, mul_comm (|d|)]

/-- Exact common feasible interval, not just a sufficient bound. -/
theorem parallelFeasible_iff (g F : ι → ℝ) (d : ℝ) (hg : ∀ i, 0 < g i) :
    ParallelFeasible g F d ↔ |d| ≤ parallelDropLimit g F := by
  unfold parallelDropLimit
  rw [Finset.le_inf'_iff]
  constructor
  · intro h i _
    exact (parallel_line_iff (g i) (F i) d (hg i)).1 (h i)
  · intro h i
    exact (parallel_line_iff (g i) (F i) d (hg i)).2 (h i (Finset.mem_univ i))

omit [Nonempty ι] in
/-- Aggregate transfer is the sum of susceptances times the common drop. -/
theorem parallelTransfer_eq (g : ι → ℝ) (d : ℝ) :
    parallelTransfer g d = (∑ i, g i) * d := by
  simp only [parallelTransfer, dcLineFlow, sub_zero, Finset.sum_mul]

/-- Every compatible aggregate absolute transfer is at most the shared rating. -/
theorem parallelTransfer_bound (g F : ι → ℝ) (d : ℝ) (hg : ∀ i, 0 < g i)
    (hd : ParallelFeasible g F d) : |parallelTransfer g d| ≤ parallelRating g F := by
  have hs : 0 ≤ ∑ i, g i := Finset.sum_nonneg fun i _ ↦ (hg i).le
  rw [parallelTransfer_eq, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left ((parallelFeasible_iff g F d hg).1 hd) hs

/-- The positive endpoint of the common interval attains the aggregate rating. -/
theorem parallelRating_attains (g F : ι → ℝ) (hg : ∀ i, 0 < g i)
    (hF : ∀ i, 0 ≤ F i) :
    ParallelFeasible g F (parallelDropLimit g F) ∧
      parallelTransfer g (parallelDropLimit g F) = parallelRating g F := by
  refine ⟨(parallelFeasible_iff g F _ hg).2 ?_, parallelTransfer_eq g _⟩
  exact (abs_of_nonneg (parallelDropLimit_nonneg g F hg hF)).le

/-- The greatest attainable signed aggregate transfer has an explicit witness. -/
theorem parallelRating_isGreatest (g F : ι → ℝ) (hg : ∀ i, 0 < g i)
    (hF : ∀ i, 0 ≤ F i) :
    IsGreatest {z : ℝ | ∃ d : ℝ, ParallelFeasible g F d ∧
      z = parallelTransfer g d} (parallelRating g F) := by
  obtain ⟨hd, hz⟩ := parallelRating_attains g F hg hF
  refine ⟨⟨parallelDropLimit g F, hd, hz.symm⟩, ?_⟩
  intro z hz
  obtain ⟨d, h, he⟩ := hz
  rw [he]
  exact (le_abs_self _).trans (parallelTransfer_bound g F d hg h)

omit [Nonempty ι] in
/-- If transfers are independent, the sum of ratings is attainable exactly. -/
theorem independentRating_isGreatest (F : ι → ℝ) (hF : ∀ i, 0 ≤ F i) :
    IsGreatest {z : ℝ | ∃ f : ι → ℝ, (∀ i, edgeFeasible (f i) (F i)) ∧
      z = ∑ i, f i} (∑ i, F i) := by
  refine ⟨⟨F, fun i ↦ ⟨by linarith only [hF i], le_rfl⟩, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨f, hf, he⟩ := hz
  rw [he]
  exact Finset.sum_le_sum fun i _ ↦ (hf i).2

/-- Independent line ratings never underestimate the physically compatible
aggregate in the common-drop model. -/
theorem parallelRating_le_independent (g F : ι → ℝ) (hg : ∀ i, 0 < g i) :
    parallelRating g F ≤ ∑ i, F i := by
  unfold parallelRating
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := (le_div_iff₀ (hg i)).1 (parallelDropLimit_le g F i)
  calc
    g i * parallelDropLimit g F = parallelDropLimit g F * g i := mul_comm _ _
    _ ≤ F i := h

/-- Two lines with susceptances 1 and 3 and rating 2 each have compatible
rating 8/3, strictly below the independent transport rating 4. -/
theorem parallel_two_line_control :
    let g : Fin 2 → ℝ := ![1, 3]
    let F : Fin 2 → ℝ := ![2, 2]
    parallelDropLimit g F = 2 / 3 ∧
      parallelRating g F = 8 / 3 ∧ (∑ i, F i) = 4 := by
  intro g F
  have hmin : parallelDropLimit g F = 2 / 3 := by
    apply le_antisymm
    · have h := parallelDropLimit_le g F (1 : Fin 2)
      norm_num [g, F] at h
      exact h
    · unfold parallelDropLimit
      apply Finset.le_inf'
      intro i _
      fin_cases i <;> norm_num [g, F]
  refine ⟨hmin, ?_, by norm_num [F, Fin.sum_univ_succ]⟩
  rw [parallelRating, hmin]
  norm_num [g, Fin.sum_univ_succ]

end EnergyLib.Grid
