-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Balance
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Deficient islands in a directed grid

For every threshold b, the total positive residual above b is bounded below
by each region's demand above b less its import capacity. A balanced flow
attains the bound at the region of nodes with residual strictly above b.
The same flow works at every threshold. Flows are lossless and each
directed arc has its own capacity.
-/

@[expose] public section
namespace EnergyLib.Grid

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The gap misses the regional residual sum by precisely the outgoing
flow plus unused import capacity. Internal transfers cancel in pairs. -/
theorem cut_identity (d : ι → ℝ) (C f : ι → ι → ℝ) (b : ℝ) (S : Finset ι) :
    (∑ i ∈ S, (residual d f i - b)) = gap d C b S +
      ∑ i ∈ S, ∑ j ∈ univ \ S, (f i j - f j i + C j i) := by
  have cancel : (∑ i ∈ S, ∑ j ∈ S, (f i j - f j i)) = 0 := by
    simp_rw [Finset.sum_sub_distrib]
    rw [Finset.sum_comm, sub_self]
  have row (i : ι) : residual d f i - b =
      (d i - b) + (∑ j ∈ univ \ S, (f i j - f j i + C j i)) -
        (∑ j ∈ univ \ S, C j i) + ∑ j ∈ S, (f i j - f j i) := by
    rw [residual, Finset.sum_add_distrib]
    have hs := Finset.sum_sdiff (f := fun j => f i j - f j i) (Finset.subset_univ S)
    linarith only [hs]
  simp_rw [row]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    cancel, gap, incoming]
  ring

/-- Every feasible dispatch pays at least the gap of every region. -/
theorem gap_le_excess (d : ι → ℝ) {C f : ι → ι → ℝ} (hf : Box C f)
    (b : ℝ) (S : Finset ι) : gap d C b S ≤ excess d f b := by
  calc
    gap d C b S ≤ ∑ i ∈ S, (residual d f i - b) := by
      rw [cut_identity d C f b S]
      apply le_add_of_nonneg_right
      apply Finset.sum_nonneg
      intro i _
      apply Finset.sum_nonneg
      intro j _
      have h₁ : 0 ≤ f i j := hf.1 i j
      have h₂ : f j i ≤ C j i := hf.2 j i
      linarith only [h₁, h₂]
    _ ≤ ∑ i ∈ S, max 0 (residual d f i - b) :=
      Finset.sum_le_sum (fun _ _ => le_max_right _ _)
    _ ≤ excess d f b := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun _ _ _ => le_max_left _ _)

/-- A balanced dispatch and its strict upper level set attain matching
primal and cut values, including at thresholds with ties. -/
theorem island_eq {d : ι → ℝ} {C f : ι → ι → ℝ} (hf : Balanced d C f) (b : ℝ) :
    gap d C b (island d f b) = excess d f b := by
  have slack : (∑ i ∈ island d f b, ∑ j ∈ univ \ island d f b,
      (f i j - f j i + C j i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    apply Finset.sum_eq_zero
    intro j hj
    have hi' : b < residual d f i := (Finset.mem_filter.mp hi).2
    have hj' : residual d f j ≤ b := le_of_not_gt (fun h =>
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    obtain ⟨hin, hout⟩ := hf.2 j i (lt_of_le_of_lt hj' hi')
    rw [hin, hout]
    ring
  calc
    gap d C b (island d f b) = ∑ i ∈ island d f b, (residual d f i - b) := by
      rw [cut_identity d C f, slack, add_zero]
    _ = ∑ i ∈ island d f b, max 0 (residual d f i - b) := by
      apply Finset.sum_congr rfl
      intro i hi
      have h : b < residual d f i := (Finset.mem_filter.mp hi).2
      exact (max_eq_right (sub_nonneg.mpr h.le)).symm
    _ = excess d f b := by
      unfold excess
      apply Finset.sum_subset (Finset.subset_univ (island d f b))
      intro i hi hn
      have h : residual d f i ≤ b := le_of_not_gt (fun he => hn (Finset.mem_filter.mpr ⟨hi, he⟩))
      exact max_eq_left (sub_nonpos.mpr h)

end EnergyLib.Grid
