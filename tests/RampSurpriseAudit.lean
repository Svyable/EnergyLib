-- SPDX-License-Identifier: 0BSD
import EnergyLib.Storage.RampSurprise
import Mathlib.Tactic

namespace EnergyLib.Storage.RampSurprise.Tests

/-- A strictly sub-envelope synthetic family (not a model of smoothness). -/
def scaledTwo : Set (ℕ → ℝ) :=
  {q | ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ q = fun k => a * rampCell 2 1 k}

private theorem scaledTwo_sum (a : ℝ) :
    cumEnergy (fun k => a * rampCell 2 1 k) 2 = 4 * a := by
  norm_num [cumEnergy, Finset.sum_range_succ, rampCell]
  ring

/-- The triangular threshold is exact even when every individual total is
strictly smaller than it. -/
theorem scaledTwo_not_attained (q : ℕ → ℝ) (hq : q ∈ scaledTwo) :
    cumEnergy q 2 < 4 := by
  obtain ⟨a, _, ha, rfl⟩ := hq
  rw [scaledTwo_sum]
  linarith

theorem scaledTwo_robust (reserve capacity : ℝ) :
    (∀ q ∈ scaledTwo, ∃ spill state,
      SpillFeasible 2 reserve capacity capacity (fun k => -q k) spill state) ↔
      reserve + 4 ≤ capacity := by
  have hbound : ∀ q ∈ scaledTwo, ∀ k < 2, q k ≤ rampCell 2 1 k := by
    rintro q ⟨a, _, ha, rfl⟩ k _
    exact mul_le_of_le_one_left (rampCell_nonneg (by norm_num) 1 k) ha.le
  have hnear : ∀ b < 2 * ((2 : ℝ) * 1) ^ 2 / 2,
      ∃ q ∈ scaledTwo, b < cumEnergy q 2 := by
    intro b hb
    have hb4 : b < 4 := by norm_num at hb; exact hb
    let a : ℝ := (max 0 b + 4) / 8
    have ham : max 0 b < 4 := max_lt_iff.mpr ⟨by norm_num, hb4⟩
    have hnon : 0 ≤ a := by
      dsimp [a]
      have h := le_max_left (0 : ℝ) b
      linarith
    have hlt : a < 1 := by
      dsimp [a]
      linarith
    refine ⟨fun k => a * rampCell 2 1 k, ⟨a, hnon, hlt, rfl⟩, ?_⟩
    rw [scaledTwo_sum]
    dsimp [a]
    have h := le_max_right (0 : ℝ) b
    linarith
  have hh := ramp_reserve_iff 2 2 1 reserve capacity scaledTwo
    (by norm_num) hbound hnear
  norm_num at hh
  exact hh

/-- A signed trace with total deficit zero may still require positive initial
reserve. The chronological envelope, not a bare total bound, is load-bearing. -/
theorem total_only_fails :
    cumEnergy (fun k => if k = 0 then (2 : ℝ) else -2) 2 = 0 ∧
    ¬ ∃ spill state,
      SpillFeasible 2 0 0 0 (fun k => -(if k = 0 then (2 : ℝ) else -2))
        spill state := by
  constructor
  · norm_num [cumEnergy, Finset.sum_range_succ]
  · intro h
    have b := (spill_fixed_initial_iff 2 0 0 0
      (fun k => -(if k = 0 then (2 : ℝ) else -2))).mp h
    have bad := b.2.1 1 (by omega)
    norm_num [cumEnergy, Finset.sum_range_succ] at bad

end EnergyLib.Storage.RampSurprise.Tests
