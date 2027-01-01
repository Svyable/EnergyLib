-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Grid.ParallelRating
import Mathlib.Tactic.Linarith

/-!
# Least upgrade cost for a signed corridor schedule

ATC-E060 with installed ratings and heterogeneous linear costs. Units are
consistent with Grid.ParallelRating. Each retrofit raises one line rating
without changing its susceptance. This is a common-angle DC model.
-/
@[expose] public noncomputable section
namespace EnergyLib.Grid
open Finset
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Additional rating required on each line. -/
def ratingTopUp (g F : ι → ℝ) (d : ℝ) (i : ι) : ℝ :=
  max 0 (|d| * g i - F i)

omit [Fintype ι] [Nonempty ι] in
/-- Componentwise least retrofit, including already slack lines. -/
theorem topUp_iff (g F z : ι → ℝ) (d : ℝ) (hg : ∀ i, 0 < g i) :
    ((∀ i, 0 ≤ z i) ∧ ParallelFeasible g (fun i => F i + z i) d) ↔
      ∀ i, ratingTopUp g F d i ≤ z i := by
  constructor
  · rintro ⟨hz, h⟩ i
    have hi := (le_div_iff₀ (hg i)).mp ((parallel_line_iff _ _ _ (hg i)).mp (h i))
    exact max_le (hz i) (by linarith)
  · intro h
    refine ⟨fun i => (le_max_left _ _).trans (h i), fun i => ?_⟩
    apply (parallel_line_iff _ _ _ (hg i)).mpr
    apply (le_div_iff₀ (hg i)).mpr
    have hi : |d| * g i - F i ≤ z i := (le_max_right _ _).trans (h i)
    linarith

/-- A target transfer is affordable exactly at or above this cost. -/
theorem schedule_cost_iff (g F c : ι → ℝ) (T B : ℝ)
    (hg : ∀ i, 0 < g i) (hc : ∀ i, 0 ≤ c i) :
    (∃ z : ι → ℝ, ∃ d : ℝ, (∀ i, 0 ≤ z i) ∧
      ParallelFeasible g (fun i => F i + z i) d ∧ parallelTransfer g d = T ∧
      (∑ i, c i * z i) ≤ B) ↔
    (∑ i, c i * ratingTopUp g F (T / ∑ j, g j) i) ≤ B := by
  have hG : 0 < ∑ j, g j := sum_pos (fun j _ => hg j) univ_nonempty
  constructor
  · rintro ⟨z, d, hz, h, ht, hb⟩
    rw [parallelTransfer_eq] at ht
    have hd : T / (∑ j, g j) = d := (div_eq_iff hG.ne').mpr (by rw [mul_comm, ht])
    rw [hd]
    exact le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      ((topUp_iff g F z d hg).mp ⟨hz, h⟩ i) (hc i)) hb
  · intro hb
    let d := T / ∑ j, g j
    obtain ⟨hz, h⟩ := (topUp_iff g F (ratingTopUp g F d) d hg).mpr (fun _ => le_rfl)
    exact ⟨_, d, hz, h, by rw [parallelTransfer_eq]; exact mul_div_cancel₀ T hG.ne', hb⟩
end EnergyLib.Grid
