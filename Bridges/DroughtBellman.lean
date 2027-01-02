-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.DroughtRunSpectrum
public import MathEconLibExamples.DynamicProgramming.StressRunReserve
import Mathlib.Tactic

/-!
# Bellman certificates for full-reset drought-run storage

This optional adapter connects EnergyLib's native finite trace capacity to
MathEconLib's exact finite-horizon Bellman episode-count result.
The latter is independently certified at
<https://github.com/Svyable/matheconlib/commit/f2400b73dbe49af424aeb624bc5e22496d420c84>
(proof gate <https://github.com/Svyable/matheconlib/actions/runs/53236407885>).
Author credit: Sven Benson; MathEconLib donor code retains Apache-2.0.
No source is vendored, and no upstream MEL acceptance is asserted.

All run lengths are positive; the common padded block length is longer than
the largest run, and each bright slot can reset even that largest deficit.
Reserve and capacity are energy units, not power. The minimax prediction
result is conditional on this model, not on measured weather or arbitrary
storage dynamics.
-/

@[expose] public noncomputable section

namespace EnergyLib.Storage.DroughtBellman

open EnergyLib.Storage EnergyLib.Storage.DroughtRuns

/-- The actual native Bellman value is one after consuming the first maximum
episode exactly when the original positive-run family has that peak. -/
theorem bellman_peak_iff (n r M : ℕ) (hr : 0 < r) (hM : 0 < M) :
    HasMaximum n r M ↔ M ≤ n ∧
      MathEconLibExamples.StressRunReserve.value M hM (r - 1) (some (n - M)) = 1 := by
  rw [maximum_iff, MathEconLibExamples.StressRunReserve.attained_peak_iff M hM r n hr]
  simp only [hr, hM, true_and]

/-- A Bellman certificate is equivalent to existence of a native physical trace
with exactly the given summary, attained maximum, and feasible storage. -/
theorem bellman_trace_exists_iff {n r M day : ℕ} (hr : 0 < r) (hM : 0 < M)
    (hday : M < day) {loss gain reserve capacity : ℝ}
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hreset : (M : ℝ) * loss ≤ gain) :
    (∃ xs : List ℕ, xs.length = r ∧ xs.sum = n ∧
      (∀ x ∈ xs, 0 < x ∧ x ≤ M) ∧ ∃ hit : M ∈ xs, ∃ initial spill state,
        SpillFeasible (xs.length * day) reserve capacity initial
          (dayTrace day (listedRun xs M hit) (fun a => block a.val loss gain)) spill state) ↔
      (M ≤ n ∧ MathEconLibExamples.StressRunReserve.value M hM (r - 1) (some (n - M)) = 1) ∧
      reserve + (M : ℝ) * loss ≤ capacity := by
  constructor
  · rintro ⟨xs, hlen, hsum, hxs, hit, initial, spill, state, hf⟩
    refine ⟨(bellman_peak_iff n r M hr hM).mp ⟨xs, hlen, hsum, hxs, hit⟩, ?_⟩
    exact (listed_trace_capacity_iff hxs hit hday hl hg hreset).mp ⟨initial, spill, state, hf⟩
  · rintro ⟨hb, hc⟩
    obtain ⟨xs, hlen, hsum, hxs, hit⟩ := (bellman_peak_iff n r M hr hM).mpr hb
    obtain ⟨initial, spill, state, hf⟩ := (listed_trace_capacity_iff hxs hit hday hl hg hreset).mpr hc
    exact ⟨xs, hlen, hsum, hxs, hit, initial, spill, state, hf⟩

/-- For any listed physical trace with a certified peak, the exact least
capacity is the reserve plus the peak's total dark-slot deficit. -/
theorem listed_capacity_least {xs : List ℕ} {M day : ℕ}
    (hxs : ∀ x ∈ xs, 0 < x ∧ x ≤ M) (hit : M ∈ xs) (hday : M < day)
    {loss gain reserve : ℝ} (hl : 0 ≤ loss) (hg : 0 ≤ gain)
    (hreset : (M : ℝ) * loss ≤ gain) :
    IsLeast {capacity : ℝ | ∃ initial spill state,
      SpillFeasible (xs.length * day) reserve capacity initial
        (dayTrace day (listedRun xs M hit) (fun a => block a.val loss gain)) spill state}
      (reserve + (M : ℝ) * loss) := by
  refine ⟨(listed_trace_capacity_iff hxs hit hday hl hg hreset).mpr le_rfl, ?_⟩
  intro cap h
  exact (listed_trace_capacity_iff hxs hit hday hl hg hreset).mp h

/-- Summary-only prediction of the least physical capacity has the exact
scaled minimax radius. The affine map is justified by listed_capacity_least
whenever the reset and padded block hypotheses hold. -/
theorem capacity_minimax (r n m : ℕ) (hr : 0 < r) (hn : r ≤ n)
    (hm : 0 < m) (hl : r * (m - 1) < n) (hu : n ≤ r * m)
    {loss : ℝ} (hLoss : 0 < loss) (reserve : ℝ) :
    (∀ M, HasMaximum n r M →
      |reserve + loss * (((m : ℝ) + (↑(n - r + 1) : ℝ)) / 2) -
        (reserve + (M : ℝ) * loss)| ≤
      loss * (((↑(n - r + 1) : ℝ) - m) / 2)) ∧
    ∀ z e : ℝ, (∀ M, HasMaximum n r M → |z - (reserve + (M : ℝ) * loss)| ≤ e) →
      loss * (((↑(n - r + 1) : ℝ) - m) / 2) ≤ e := by
  obtain ⟨hupper, hlower⟩ :=
    MathEconLibExamples.StressRunReserve.summary_only_minimax r n m hr hn hm hl hu
  constructor
  · intro M h
    have hM := ((maximum_iff n r M).mp h).2.1
    have hb := (bellman_peak_iff n r M hr hM).mp h
    have hbound := hupper M hM hb
    rw [show reserve + loss * (((m : ℝ) + (↑(n - r + 1) : ℝ)) / 2) -
          (reserve + (M : ℝ) * loss) =
          loss * (((m : ℝ) + (↑(n - r + 1) : ℝ)) / 2 - M) by ring,
      abs_mul, abs_of_pos hLoss]
    exact mul_le_mul_of_nonneg_left hbound hLoss.le
  · intro z e he
    have hscaled (M : ℕ) (hM : 0 < M)
        (h : M ≤ n ∧ MathEconLibExamples.StressRunReserve.value M hM (r - 1)
          (some (n - M)) = 1) : |(z - reserve) / loss - M| ≤ e / loss := by
      have hb := he M ((bellman_peak_iff n r M hr hM).mpr h)
      rw [show (z - reserve) / loss - M =
          (z - (reserve + (M : ℝ) * loss)) / loss by field_simp [hLoss.ne']; ring,
        abs_div, abs_of_pos hLoss]
      exact div_le_div_of_nonneg_right hb hLoss.le
    have hb := hlower ((z - reserve) / loss) (e / loss) hscaled
    simpa only [mul_comm] using (le_div_iff₀ hLoss).mp hb

end EnergyLib.Storage.DroughtBellman
