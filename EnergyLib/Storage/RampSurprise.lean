-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.SpillCapacity

/-!
# Firm reserve for indistinguishable ramp-limited load continuations

An additional net-load surprise is expressed as signed energy increments:
positive q consumes stored energy, negative q is surplus that may be spilled.
All histories open at the same full stock, and the terminal reserve is
protected. Storage is ideal, lossless, with no separate discharge power cap
or later replenishment beyond the supplied net increments.

A common per-cell upper envelope and joint near-attainment of its total are
explicit hypotheses. The theorem does not assume the envelope itself is a
realizable smooth future. Equal-width integrated linear ramp envelopes give
the exact conditional reserve threshold. The smooth interpolation and
integral transport are separate mathematical obligations.
-/

@[expose] public section
noncomputable section

namespace EnergyLib.Storage.RampSurprise

open scoped BigOperators

private theorem cumulative_neg (q : ℕ → ℝ) (j : ℕ) :
    cumEnergy (fun k => -q k) j = -cumEnergy q j := by
  simp [cumEnergy, Finset.sum_neg_distrib]

/-- Pointwise upper bounds control every chronological interval, not just
the full-horizon sum; this permits signed surprises and optional spill. -/
theorem interval_upper {n : ℕ} {q U : ℕ → ℝ}
    (h : ∀ k < n, q k ≤ U k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    cumEnergy q j - cumEnergy q i ≤ cumEnergy U j - cumEnergy U i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases he : i = j + 1
    · simp [he]
    · have hb := ih (by omega) (by omega)
      rw [prefix_succ q j, prefix_succ U j]
      linarith only [hb, h j (by omega)]

private theorem cumulative_mono {n : ℕ} {U : ℕ → ℝ}
    (hU : ∀ k < n, 0 ≤ U k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    cumEnergy U i ≤ cumEnergy U j := by
  have h := interval_upper (q := fun _ => 0) hU hij hj
  simpa [cumEnergy, sub_nonneg] using h

/-- Native storage feasibility for every trace below a single nonnegative
upper envelope, with the same full opening stock for all traces. -/
theorem feasible_of_upper {n : ℕ} {reserve capacity : ℝ} {q U : ℕ → ℝ}
    (hU : ∀ k < n, 0 ≤ U k) (hq : ∀ k < n, q k ≤ U k)
    (hc : reserve + cumEnergy U n ≤ capacity) :
    ∃ spill state,
      SpillFeasible n reserve capacity capacity (fun k => -q k) spill state := by
  apply (spill_fixed_initial_iff n reserve capacity capacity (fun k => -q k)).mpr
  refine ⟨le_rfl, ?_, ?_⟩
  · intro j hj
    have hb := interval_upper hq (i := 0) (j := j) (by omega) hj
    simp only [prefix_zero, sub_zero] at hb
    have hmax := cumulative_mono hU hj le_rfl
    rw [cumulative_neg]
    linarith only [hc, hb, hmax]
  · intro i j hij hj
    have hb := interval_upper hq hij hj
    have hmax := cumulative_mono hU hj le_rfl
    have hmin := cumulative_mono hU (i := 0) (j := i) (by omega) (by omega)
    rw [prefix_zero] at hmin
    rw [cumulative_neg, cumulative_neg]
    linarith only [hc, hb, hmax, hmin]

/-- An exact robust threshold when the upper envelope is jointly
approximable in total. No maximum-realizing trace is assumed. -/
theorem robust_reserve_iff (n : ℕ) (reserve capacity : ℝ)
    (U : ℕ → ℝ) (A : Set (ℕ → ℝ))
    (hU : ∀ k < n, 0 ≤ U k)
    (hbound : ∀ q ∈ A, ∀ k < n, q k ≤ U k)
    (hnear : ∀ b < cumEnergy U n, ∃ q ∈ A, b < cumEnergy q n) :
    (∀ q ∈ A, ∃ spill state,
      SpillFeasible n reserve capacity capacity (fun k => -q k) spill state) ↔
      reserve + cumEnergy U n ≤ capacity := by
  constructor
  · intro hall
    by_contra hn
    have hb : capacity - reserve < cumEnergy U n := by linarith
    obtain ⟨q, hq, hstrict⟩ := hnear (capacity - reserve) hb
    have hf := (spill_fixed_initial_iff n reserve capacity capacity
      (fun k => -q k)).mp (hall q hq)
    have h := hf.2.1 n le_rfl
    rw [cumulative_neg] at h
    linarith only [hstrict, h]
  · intro hc q hq
    exact feasible_of_upper hU (hbound q hq) hc

/-- Integral of the linear load envelope L*t on equal-width cell k. -/
def rampCell (L step : ℝ) (k : ℕ) : ℝ :=
  L * step ^ 2 * ((k : ℝ) + 1 / 2)

theorem rampCell_nonneg {L : ℝ} (hL : 0 ≤ L) (step : ℝ) (k : ℕ) :
    0 ≤ rampCell L step k := by
  unfold rampCell
  positivity

/-- The exact finite sum equals the continuous triangular envelope, for
any partition count with equal-width cells. -/
theorem ramp_total (L step : ℝ) (n : ℕ) :
    cumEnergy (rampCell L step) n = L * ((n : ℝ) * step) ^ 2 / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefix_succ, ih, rampCell]
    push_cast
    ring

/-- Conditional actual reserve client for integrated ramp-load continuations.
The joint near-attainment premise is essential and may hold without any
single trace realizing the triangular envelope. -/
theorem ramp_reserve_iff (n : ℕ) (L step reserve capacity : ℝ)
    (A : Set (ℕ → ℝ)) (hL : 0 ≤ L)
    (hbound : ∀ q ∈ A, ∀ k < n, q k ≤ rampCell L step k)
    (hnear : ∀ b < L * ((n : ℝ) * step) ^ 2 / 2,
      ∃ q ∈ A, b < cumEnergy q n) :
    (∀ q ∈ A, ∃ spill state,
      SpillFeasible n reserve capacity capacity (fun k => -q k) spill state) ↔
      reserve + L * ((n : ℝ) * step) ^ 2 / 2 ≤ capacity := by
  have h : ∀ b < cumEnergy (rampCell L step) n,
      ∃ q ∈ A, b < cumEnergy q n := by
    intro b hb
    rw [ramp_total] at hb
    exact hnear b hb
  simpa only [ramp_total] using
    robust_reserve_iff n reserve capacity (rampCell L step) A
      (fun k _ => rampCell_nonneg hL step k) hbound h

/-- Buying additional usable capacity has an exact least feasible amount.
For a nonnegative per-unit price, that amount also minimizes its purchase bill. -/
theorem ramp_purchase_iff (n : ℕ) (L step reserve capacity buy : ℝ)
    (A : Set (ℕ → ℝ)) (hL : 0 ≤ L)
    (hbound : ∀ q ∈ A, ∀ k < n, q k ≤ rampCell L step k)
    (hnear : ∀ b < L * ((n : ℝ) * step) ^ 2 / 2,
      ∃ q ∈ A, b < cumEnergy q n) :
    (0 ≤ buy ∧ ∀ q ∈ A, ∃ spill state,
      SpillFeasible n reserve (capacity + buy) (capacity + buy)
        (fun k => -q k) spill state) ↔
      max 0 (reserve + L * ((n : ℝ) * step) ^ 2 / 2 - capacity) ≤ buy := by
  rw [ramp_reserve_iff n L step reserve (capacity + buy) A hL hbound hnear,
    max_le_iff]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, by linarith only [h]⟩
  · rintro ⟨h0, h⟩
    exact ⟨h0, by linarith only [h]⟩

end EnergyLib.Storage.RampSurprise
end
