/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Storage.DailyRefill

/-!
# A maximal daily cycle from the first boundary

The two-day capacity test in `supplies_forever_iff` permits a transient starting full. Here
the refill decisions and levels must repeat from the outset. Take the second day of the
fullest plan as the first day of a new plan. This closes the cycle without increasing
capacity. It also maximizes the level at every boundary among all daily repeating plans.

A transient plan can start fuller. For a periodic competitor we may compare
levels one day later, when the fullest plan has already settled.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

variable {day : ℕ} {reserve capacity : ℝ} {demand refill added state : ℕ → ℝ}

/-- A common plan on every horizon, repeating both the actions and the boundary levels
from the first day. -/
def DailyCycle (day : ℕ) (reserve capacity : ℝ) (demand refill added state : ℕ → ℝ) : Prop :=
  (∀ n, Supplies n reserve capacity (state 0) demand refill added state) ∧
    (∀ k, added (k + day) = added k) ∧ (∀ k, state (k + day) = state k)

/-- Every daily cycle is dominated by the second day of the full-start plan. -/
theorem DailyCycle.state_le_second_day
    (h : DailyCycle day reserve capacity demand refill added state) (k : ℕ) :
    state k ≤ spillState (surplus demand refill) capacity 0 (k + day) := by
  have hle := (h.1 (k + day)).state_le_fullest (k := k + day) le_rfl
  rw [h.2.2 k] at hle
  exact hle

/-- Under the two-day test, shift the full-start plan by one day. Its states repeat by
reflection, and the balance equation then forces its refill decisions to repeat too. -/
theorem second_day_cycle (hday : 0 < day) (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hdemand : ∀ k, 0 ≤ demand k)
    (hrefill : ∀ k, 0 ≤ refill k) (hbal : 0 ≤ cumEnergy (surplus demand refill) day)
    (hcap : reserve + maxDrawdown (surplus demand refill) (2 * day) ≤ capacity) :
    DailyCycle day reserve capacity demand refill (fun k => fullestRefill demand refill (k + day))
      (fun k => spillState (surplus demand refill) capacity 0 (k + day)) := by
  let a := fullestRefill demand refill
  let s := spillState (surplus demand refill) capacity 0
  have hper : ∀ k, surplus demand refill (k + day) = surplus demand refill k := by
    intro k
    unfold surplus
    rw [hd, hr]
  have hfull : ∀ n, Supplies n reserve capacity capacity demand refill a s := by
    intro n
    refine fullest_supplies (fun k _ => hdemand k) (fun k _ => hrefill k)
      ((maxDrawdown_le_iff _ n _).mp ?_)
    linarith [maxDrawdown_le_two_days hday hper hbal n]
  have hs : ∀ k, s (k + day + day) = s (k + day) := fun k =>
    spillState_add_day hper hbal capacity (k := k + day) (by omega)
  have hstep : ∀ k, s (k + 1 + day) = s (k + day) + (a (k + day) - demand k) := by
    intro k
    rw [show k + 1 + day = k + day + 1 by omega]
    have h : s (k + day + 1) = s (k + day) + (a (k + day) - demand (k + day)) :=
      (hfull (k + day + 1)).2.2.1 (k + day) (by omega)
    rwa [hd k] at h
  refine ⟨fun n => ⟨fun k hk => ?_, rfl, fun k _ => hstep k, fun k hk => ?_⟩, ?_, hs⟩
  · have h := (hfull (n + day)).1 (k + day) (by omega)
    rwa [hr k] at h
  · exact (hfull (n + day)).2.2.2 (k + day) (by omega)
  · intro k
    change a (k + day + day) = a (k + day)
    have h := hstep (k + day)
    rw [show k + day + 1 = k + 1 + day by omega, hs (k + 1), hs k, hd k] at h
    linarith [hstep k]

/-- **No extra capacity for immediate periodicity.** A daily cycle that simultaneously
maximizes storage at all times exists exactly under the ordinary two-day test. -/
theorem maximal_daily_cycle_iff (hday : 0 < day) (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hdemand : ∀ k, 0 ≤ demand k)
    (hrefill : ∀ k, 0 ≤ refill k) :
    (∃ a s, DailyCycle day reserve capacity demand refill a s ∧
      ∀ a' s', DailyCycle day reserve capacity demand refill a' s' → ∀ k, s' k ≤ s k) ↔
      0 ≤ cumEnergy (surplus demand refill) day ∧
        reserve + maxDrawdown (surplus demand refill) (2 * day) ≤ capacity := by
  constructor
  · rintro ⟨a, s, h, _⟩
    exact (supplies_forever_iff hday hd hr hdemand hrefill).mp ⟨s 0, a, s, h.1⟩
  · rintro ⟨hbal, hcap⟩
    exact ⟨_, _, second_day_cycle hday hd hr hdemand hrefill hbal hcap,
      fun _ _ h k => h.state_le_second_day k⟩

/-- In the three-period example every daily cycle starts at exactly one unit.
The full-start plan can instead start at two and still serve all future draws. -/
theorem midday_cycle_start :
    (∀ a s, DailyCycle 3 0 2 steadyDemand middayRefill a s → s 0 = 1) ∧
      ∃ a s, ∀ n, Supplies n 0 2 2 steadyDemand middayRefill a s := by
  constructor
  · intro a s h
    have hu := h.state_le_second_day 0
    norm_num [spillState, runningHigh, cumEnergy, surplus, steadyDemand, middayRefill,
      Finset.sum_range_succ] at hu
    have hl := (h.1 1).interval_le (Nat.zero_le 1) le_rfl
    norm_num [cumEnergy, surplus, steadyDemand, middayRefill] at hl
    linarith [((h.1 1).2.2.2 1 le_rfl).1]
  · have hp : ∀ k, surplus steadyDemand middayRefill (k + 3) =
        surplus steadyDemand middayRefill k := by
      intro k
      simp [surplus, steadyDemand, middayRefill]
    have hb := one_day_misses_midnight.1.ge
    refine ⟨_, _, fun n => fullest_supplies (fun k _ => by norm_num [steadyDemand])
      (fun k _ => by unfold middayRefill; split_ifs <;> norm_num)
      ((maxDrawdown_le_iff _ n _).mp ?_)⟩
    linarith [maxDrawdown_le_two_days (by norm_num) hp hb n, one_day_misses_midnight.2.2]

end

end EnergyLib.Storage
