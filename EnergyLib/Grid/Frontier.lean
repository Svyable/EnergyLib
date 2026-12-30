-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Equalize
public import EnergyLib.Grid.Islands
public import EnergyLib.Reliability.FleetSecurity

/-!
# One routing minimizes shortage at every threshold

The same flow minimizes total shortfall and the sum of the k largest positive
shortfalls for every k. It may depend on realized capacities and net needs.
The threshold is a common allowance in identical units at every vertex.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid

open Finset EnergyLib.Reliability.FleetSecurity

variable {ι : Type*} [Fintype ι]

theorem excess_nonneg (d : ι → ℝ) (f : ι → ι → ℝ) (b : ℝ) :
    0 ≤ excess d f b :=
  sum_nonneg fun _ _ => le_max_left _ _

theorem excess_zero_iff (d : ι → ℝ) (f : ι → ι → ℝ) (b : ℝ) :
    excess d f b = 0 ↔ ∀ i, residual d f i ≤ b := by
  constructor
  · intro h i
    have hl : max 0 (residual d f i - b) ≤ excess d f b :=
      single_le_sum (f := fun j => max 0 (residual d f j - b))
        (fun _ _ => le_max_left _ _) (mem_univ i)
    exact sub_nonpos.mp ((le_max_right _ _).trans (hl.trans_eq h))
  · intro h
    exact sum_eq_zero fun i _ => max_eq_left (sub_nonpos.mpr (h i))

theorem island_nested (d : ι → ℝ) (f : ι → ι → ℝ) {b c : ℝ} (h : b ≤ c) :
    island d f c ⊆ island d f b := by
  intro i hi
  exact mem_filter.mpr ⟨mem_univ i, h.trans_lt (mem_filter.mp hi).2⟩

variable [DecidableEq ι]

/-- A single dispatch and a nested family of cuts certify every threshold. -/
theorem all_thresholds (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    ∃ f, Balanced d C f ∧ ∀ b,
      (∀ g, Box C g → excess d f b ≤ excess d g b) ∧
      (∀ S, gap d C b S ≤ excess d f b) ∧
      gap d C b (island d f b) = excess d f b := by
  obtain ⟨f, hf⟩ := exists_balanced d C hC
  refine ⟨f, hf, fun b => ⟨?_, gap_le_excess d hf.1 b, island_eq hf b⟩⟩
  intro g hg
  exact (island_eq hf b).symm.le.trans (gap_le_excess d hg b _)

/-- Any flow and a matching cut suffice, regardless of how they were found. -/
theorem certify {d : ι → ℝ} {C f : ι → ι → ℝ} {b : ℝ} {S : Finset ι}
    (hf : Box C f) (he : excess d f b = gap d C b S) :
    (∀ g, Box C g → excess d f b ≤ excess d g b) ∧
    (∀ A, gap d C b A ≤ gap d C b S) := by
  exact ⟨fun g hg => he.le.trans (gap_le_excess d hg b S),
    fun A => (gap_le_excess d hf b A).trans he.le⟩

theorem budget_iff (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) (b limit : ℝ) :
    (∃ f, Box C f ∧ excess d f b ≤ limit) ↔ ∀ S, gap d C b S ≤ limit := by
  constructor
  · rintro ⟨f, hf, h⟩ S
    exact (gap_le_excess d hf b S).trans h
  · intro h
    obtain ⟨f, hf⟩ := exists_balanced d C hC
    exact ⟨f, hf.1, (island_eq hf b).symm.le.trans (h _)⟩

/-- The grid clears iff no region needs more than its import capability. -/
theorem route_iff (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    (∃ f, Box C f ∧ ∀ i, residual d f i ≤ 0) ↔
      ∀ S : Finset ι, (∑ i ∈ S, d i) ≤ incoming C S := by
  calc
    _ ↔ (∃ f, Box C f ∧ excess d f 0 ≤ 0) := by
      refine exists_congr fun f => and_congr_right fun _ => ?_
      rw [← excess_zero_iff]
      exact ⟨fun he => he.le, fun hl => le_antisymm hl (excess_nonneg d f 0)⟩
    _ ↔ _ := by
      rw [budget_iff d C hC]
      simp only [gap, sub_zero, sub_nonpos]

theorem obstruction_iff (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    (¬ ∃ f, Box C f ∧ ∀ i, residual d f i ≤ 0) ↔
      ∃ S : Finset ι, incoming C S < ∑ i ∈ S, d i := by
  rw [route_iff d C hC, not_forall]
  simp only [not_le]

/-- Reuse the outage cutoff dual on residuals. Any subset of at most k
nodes under a balanced dispatch loses no more than some subset of at
most k under any competing dispatch. Surpluses can be omitted. -/
theorem worst_k {d : ι → ℝ} {C f g : ι → ι → ℝ} (hf : Balanced d C f)
    (hg : Box C g) (k : ℕ) :
    ∃ T : Finset ι, T.card ≤ k ∧ ∀ S : Finset ι, S.card ≤ k →
      (∑ i ∈ S, residual d f i) ≤ ∑ i ∈ T, residual d g i := by
  obtain ⟨T, t, ht, _⟩ := exists_certificate (residual d g) k
  refine ⟨T, ht.1, fun S hS => ?_⟩
  rw [loss_eq_threshold (residual d g) k ht]
  refine (loss_le_threshold (residual d f) k S hS ht.2.1).trans ?_
  exact add_le_add le_rfl ((island_eq hf t).symm.le.trans (gap_le_excess d hg t _))

theorem simultaneous_worst_k (d : ι → ℝ) (C : ι → ι → ℝ) (hC : 0 ≤ C) :
    ∃ f, Box C f ∧ ∀ k : ℕ, ∀ g, Box C g →
      ∃ T : Finset ι, T.card ≤ k ∧ ∀ S : Finset ι, S.card ≤ k →
        (∑ i ∈ S, residual d f i) ≤ ∑ i ∈ T, residual d g i := by
  obtain ⟨f, hf⟩ := exists_balanced d C hC
  exact ⟨f, hf.1, fun k _ hg => worst_k hf hg k⟩

end EnergyLib.Grid
