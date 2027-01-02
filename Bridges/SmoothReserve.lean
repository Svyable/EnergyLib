-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RampSurprise
public import WaveLib.Forecasting.SmoothHorizon
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Smooth-history reserve: actual integration into native storage

Use the verified WaveLib SmoothHorizon theorem (c23af224) without
reconstructing its flat functions. Signed extra net load is integrated over
equal time cells. The required full-opening usable reserve is exactly the
protected floor plus the triangular ramp area. This is a discrete-boundary
lossless storage guarantee, not a continuous dispatch safety claim.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Interval
open EnergyLib.Storage
open EnergyLib.Storage.RampSurprise
open WaveLib.SmoothHorizon

namespace EnergyLib.SmoothReserve

/-- Exact integrated signed surprise over time cell k. -/
def cellLoad (f : ℝ → ℝ) (step : ℝ) (k : ℕ) : ℝ :=
  ∫ t in (k : ℝ)*step..((k+1 : ℕ) : ℝ)*step, f t

/-- Adjacent interval integrals telescope into the native cumulative load. -/
theorem cellLoad_total {f : ℝ → ℝ} (hf : Continuous f) (step : ℝ) (n : ℕ) :
    cumEnergy (cellLoad f step) n = ∫ t in 0..(n : ℝ)*step, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [prefix_succ, ih, cellLoad]
    exact intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)

/-- Native donor secant bound gives the exact upper function on [0,∞). -/
theorem point_upper {L t : ℝ} {f : ℝ → ℝ} (hf : Admissible L f) (ht : 0 ≤ t) :
    f t ≤ L*t := by
  have hb := admissible_secant_bound ht hf
  simp only [hf.2.1 0 le_rfl, sub_zero] at hb
  exact (le_abs_self _).trans hb

/-- Every cell integral lies below the exact integrated linear envelope. -/
theorem cell_upper {L step : ℝ} {f : ℝ → ℝ} (hf : Admissible L f)
    (hs : 0 ≤ step) (k : ℕ) :
    cellLoad f step k ≤ rampCell L step k := by
  have ha : (0 : ℝ) ≤ (k : ℝ)*step := by positivity
  have hab : (k : ℝ)*step ≤ ((k+1 : ℕ) : ℝ)*step := by
    push_cast
    nlinarith
  have hlin : Continuous (fun t : ℝ => L*t) := continuous_const.mul continuous_id
  have h := intervalIntegral.integral_mono_on (μ := volume) hab
    (hf.1.continuous.intervalIntegrable _ _) (hlin.intervalIntegrable _ _)
    (fun t ht => point_upper hf (ha.trans ht.1))
  unfold cellLoad rampCell
  rw [intervalIntegral.integral_const_mul, integral_id] at h
  push_cast at h
  nlinarith only [h]

/-- A near-extreme endpoint pair gives a single continuation near the whole
triangular envelope, rather than independent worst cases in each cell. -/
theorem integral_near {L h b : ℝ} (hL : 0 ≤ L) (hh : 0 ≤ h)
    (hb : b < L*h^2/2) :
    ∃ f : ℝ → ℝ, Admissible L f ∧ b < ∫ t in 0..h, f t := by
  by_cases hd : L = 0 ∨ h = 0
  · have htarget : L*h^2/2 = 0 := by
      rcases hd with rfl | rfl
      · simp
      · simp
    have hz : Admissible L (fun _ => 0) := by
      refine ⟨contDiff_const, fun _ _ => rfl, ?_⟩
      intro t
      simpa using hL
    refine ⟨fun _ => 0, hz, ?_⟩
    simpa [htarget] using hb
  · have hLp : 0 < L := lt_of_le_of_ne hL (fun he => hd (Or.inl he.symm))
    have hhp : 0 < h := lt_of_le_of_ne hh (fun he => hd (Or.inr he.symm))
    let e : ℝ := (L*h^2/2-b)/(2*h)
    have he : 0 < e := div_pos (sub_pos.mpr hb) (by positivity)
    obtain ⟨f,g,hf,hg,hgap⟩ := admissible_pair_near hLp hhp he
    have hgmin := (abs_le.mp (admissible_future_bound hhp hg)).1
    have hlow : ∀ t ∈ Icc (0 : ℝ) h, L*t-e ≤ f t := by
      intro t ht
      have hs := (abs_le.mp (admissible_secant_bound ht.2 hf)).2
      linarith only [hgmin,hgap,hs]
    have hc : Continuous (fun t : ℝ => L*t-e) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hi := intervalIntegral.integral_mono_on (μ := volume) hh (hc.intervalIntegrable _ _)
      (hf.1.continuous.intervalIntegrable _ _) hlow
    rw [intervalIntegral.integral_sub (μ := volume)
      ((continuous_const.mul continuous_id).intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      integral_id, intervalIntegral.integral_const] at hi
    norm_num [smul_eq_mul] at hi
    have heq : e*(2*h) = L*h^2/2-b := div_mul_cancel₀ _ (by positivity)
    exact ⟨f,hf,by nlinarith only [hi,heq,hb]⟩

/-- Actual native storage guarantee for all globally admissible smooth loads.
Both L=0 and zero-length horizons are included. The smooth load is integrated
exactly, not approximated by a sample-and-hold rule. -/
theorem smooth_reserve_iff (n : ℕ) (L step reserve capacity : ℝ)
    (hL : 0 ≤ L) (hs : 0 ≤ step) :
    (∀ f : ℝ → ℝ, Admissible L f → ∃ spill state,
      SpillFeasible n reserve capacity capacity (fun k => -cellLoad f step k) spill state) ↔
      reserve + L*((n : ℝ)*step)^2/2 ≤ capacity := by
  let A : Set (ℕ → ℝ) := {q | ∃ f : ℝ → ℝ, Admissible L f ∧ q = cellLoad f step}
  have hbound : ∀ q ∈ A, ∀ k < n, q k ≤ rampCell L step k := by
    rintro q ⟨f,hf,rfl⟩ k _
    exact cell_upper hf hs k
  have hnear : ∀ b < L*((n : ℝ)*step)^2/2, ∃ q ∈ A, b < cumEnergy q n := by
    intro b hb
    obtain ⟨f,hf,hi⟩ := integral_near hL (by positivity : 0 ≤ (n : ℝ)*step) hb
    exact ⟨cellLoad f step, ⟨f,hf,rfl⟩, by rwa [cellLoad_total hf.1.continuous]⟩
  have h := ramp_reserve_iff n L step reserve capacity A hL hbound hnear
  constructor
  · intro hall
    apply h.mp
    rintro q ⟨f,hf,rfl⟩
    exact hall f hf
  · intro hc f hf
    exact h.mpr hc (cellLoad f step) ⟨f,hf,rfl⟩

/-- Least nonnegative purchase to supplement a given full opening stock. -/
theorem smooth_purchase_iff (n : ℕ) (L step reserve capacity buy : ℝ)
    (hL : 0 ≤ L) (hs : 0 ≤ step) :
    (0 ≤ buy ∧ ∀ f : ℝ → ℝ, Admissible L f → ∃ spill state,
      SpillFeasible n reserve (capacity+buy) (capacity+buy)
        (fun k => -cellLoad f step k) spill state) ↔
      max 0 (reserve+L*((n : ℝ)*step)^2/2-capacity) ≤ buy := by
  rw [smooth_reserve_iff n L step reserve (capacity+buy) hL hs, max_le_iff]
  constructor
  · rintro ⟨h0,h⟩
    exact ⟨h0,by linarith only [h]⟩
  · rintro ⟨h0,h⟩
    exact ⟨h0,by linarith only [h]⟩

theorem two_cells (reserve capacity : ℝ) :
    (∀ f : ℝ → ℝ, Admissible 2 f → ∃ spill state,
      SpillFeasible 2 reserve capacity capacity (fun k => -cellLoad f 1 k) spill state) ↔
      reserve+4 ≤ capacity := by
  have h := smooth_reserve_iff 2 2 1 reserve capacity (by norm_num) (by norm_num)
  norm_num at h
  exact h

end EnergyLib.SmoothReserve
