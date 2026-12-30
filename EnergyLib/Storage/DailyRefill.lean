/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Storage.SpillCapacity
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Storage refilled by choice, on a day that repeats

`SpillCapacity` fixes the net increments and lets surplus be discarded. Here refilling is a
decision: in period `k` add any amount between zero and `refill k`, while `demand k` must be
drawn in full. The two models need the same capacity, `reserve + maxDrawdown`, so the
existing theorem sizes this one too (`exists_supplies_iff`).

What is new is the repeating day. If demand and refill capability repeat every `day` periods,
one plan works on every horizon exactly when

* a day's refill capability covers a day's demand, and
* the capacity covers the maximum drawdown over **two** consecutive days.

One day is not enough: the worst run may cross midnight (`one_day_misses_midnight`). Two are
always enough: the worst run starts in the first day and lasts at most a day
(`drawdown_two_days_le_iff`).

## Credit

The maximum of a running deficit as a storage size is classical: Rippl's mass curve (1883) and
the sequent-peak method of Thomas and Burden (1963), whose usual hand calculation also runs
through the record twice. The recursion is the one-sided reflection (Lindley) recursion.

## Scope

Lossless store, known demand and refill capability, limits checked at period boundaries. A
prescribed loss per period can be added to `demand`. Proportional leakage and forecast error
are not modeled.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

/-- Largest possible net change in each period: refill at full capability, then draw. -/
def surplus (demand refill : ℕ → ℝ) (k : ℕ) : ℝ := refill k - demand k

/-- The schedule `added` respects the refill capability, meets `demand` for `n` periods and
keeps `state` between reserve and capacity. -/
def Supplies (n : ℕ) (reserve capacity initial : ℝ) (demand refill added state : ℕ → ℝ) : Prop :=
  (∀ k < n, 0 ≤ added k ∧ added k ≤ refill k) ∧
    Feasible n reserve capacity initial (fun k => added k - demand k) state

variable {n : ℕ} {reserve capacity initial : ℝ} {demand refill added state : ℕ → ℝ}

/-- Across any run the state gains at most the run's surplus. -/
theorem Supplies.interval_le (h : Supplies n reserve capacity initial demand refill added state)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    state j ≤ state i + cumEnergy (surplus demand refill) j -
      cumEnergy (surplus demand refill) i := by
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ j hij ih =>
    have hstep : state (j + 1) = state j + (added j - demand j) := h.2.2.1 j (by omega)
    have hcap := (h.1 j (by omega)).2
    have hprev := ih (by omega)
    have hs : surplus demand refill j = refill j - demand j := rfl
    rw [hstep, prefix_succ, hs]
    linarith

/-- Any workable plan forces every drawdown to fit between reserve and capacity. -/
theorem Supplies.drawdown_le (h : Supplies n reserve capacity initial demand refill added state)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    cumEnergy (surplus demand refill) i - cumEnergy (surplus demand refill) j ≤
      capacity - reserve := by
  have h1 := h.interval_le hij hj
  have h2 := (h.2.2.2 j hj).1
  have h3 := (h.2.2.2 i (hij.trans hj)).2
  linarith

/-- The refill rule of the fullest plan: add all that fits. -/
def fullestRefill (demand refill : ℕ → ℝ) (k : ℕ) : ℝ :=
  refill k - greedySpill (surplus demand refill) 0 k

/-- Starting full and adding all that fits works whenever every drawdown fits. The plan does
not depend on the horizon. -/
theorem fullest_supplies (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k)
    (hfit : ∀ i j, i ≤ j → j ≤ n → cumEnergy (surplus demand refill) i -
      cumEnergy (surplus demand refill) j ≤ capacity - reserve) :
    Supplies n reserve capacity capacity demand refill (fullestRefill demand refill)
      (spillState (surplus demand refill) capacity 0) := by
  refine ⟨fun k hk => ?_, ?_, fun k _ => ?_, fun k hk => ?_⟩
  · have hb := greedySpill_bounds (surplus demand refill) (offset := 0) le_rfl k
    have hm : max 0 (surplus demand refill k) ≤ refill k :=
      max_le (hrefill k hk) (by unfold surplus; linarith [hdemand k hk])
    unfold fullestRefill
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  · simp [spillState, runningHigh]
  · change spillState (surplus demand refill) capacity 0 (k + 1) =
      spillState (surplus demand refill) capacity 0 k + (fullestRefill demand refill k - demand k)
    rw [spillState_succ]
    unfold fullestRefill surplus
    ring
  · unfold spillState
    refine ⟨?_, ?_⟩
    · rcases runningHigh_attained (surplus demand refill) 0 k with he | ⟨i, hi, he⟩
      · have := hfit 0 k (Nat.zero_le k) hk
        rw [prefix_zero] at this
        rw [he]
        linarith
      · have := hfit i k hi hk
        rw [he]
        linarith
    · linarith [prefix_le_runningHigh (surplus demand refill) (offset := 0) le_rfl (le_refl k)]

/-- **Refilling by choice needs exactly the spill capacity.** -/
theorem exists_supplies_iff (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k) :
    (∃ initial added state, Supplies n reserve capacity initial demand refill added state) ↔
      reserve + maxDrawdown (surplus demand refill) n ≤ capacity := by
  constructor
  · rintro ⟨_, _, _, h⟩
    have := (maxDrawdown_le_iff (surplus demand refill) n (capacity - reserve)).mpr
      fun i j hij hj => h.drawdown_le hij hj
    linarith
  · intro h
    exact ⟨_, _, _, fullest_supplies hdemand hrefill
      ((maxDrawdown_le_iff _ n _).mp (by linarith))⟩

/-- **Given starting level.** Besides the drawdown condition, every deficit counted from time
zero must fit between the reserve and the starting level. Same criterion as
`spill_fixed_initial_iff`. -/
theorem exists_supplies_from_iff (hdemand : ∀ k < n, 0 ≤ demand k)
    (hrefill : ∀ k < n, 0 ≤ refill k) :
    (∃ added state, Supplies n reserve capacity initial demand refill added state) ↔
      ∃ spill state, SpillFeasible n reserve capacity initial (surplus demand refill)
        spill state := by
  constructor
  · rintro ⟨added, state, h⟩
    have h0 : state 0 = initial := h.2.1
    refine (spill_fixed_initial_iff n reserve capacity initial _).mpr
      ⟨h0 ▸ (h.2.2.2 0 (Nat.zero_le n)).2, fun j hj => ?_, fun i j hij hj => h.drawdown_le hij hj⟩
    have h1 := h.interval_le (Nat.zero_le j) hj
    rw [prefix_zero, h0] at h1
    linarith [(h.2.2.2 j hj).1]
  · rintro ⟨spill, state, h0, hstep, hspill, hbounds⟩
    refine ⟨fun k => refill k - spill k, state, fun k hk => ?_, h0, fun k hk => ?_, hbounds⟩
    · have hm : max 0 (surplus demand refill k) ≤ refill k :=
        max_le (hrefill k hk) (by unfold surplus; linarith [hdemand k hk])
      exact ⟨by linarith [(hspill k hk).2], by linarith [(hspill k hk).1]⟩
    · change state (k + 1) = state k + (refill k - spill k - demand k)
      rw [hstep k hk]
      unfold surplus
      ring

/-- Every workable plan sits at or below the fullest one at every boundary, including plans
that leave refill unused while the store is being drawn down. -/
theorem Supplies.state_le_fullest
    (h : Supplies n reserve capacity initial demand refill added state) {k : ℕ} (hk : k ≤ n) :
    state k ≤ spillState (surplus demand refill) capacity 0 k := by
  unfold spillState
  rcases runningHigh_attained (surplus demand refill) 0 k with he | ⟨i, hi, he⟩
  · have h1 := h.interval_le (Nat.zero_le k) hk
    rw [prefix_zero] at h1
    rw [he]
    linarith [(h.2.2.2 0 (Nat.zero_le n)).2]
  · have h1 := h.interval_le hi hk
    rw [he]
    linarith [(h.2.2.2 i (hi.trans hk)).2]

/-- The smallest store is the minimum of `requiredCapacity` over all admissible refill
schedules, and the fullest plan attains it. -/
theorem isLeast_requiredCapacity (n : ℕ) (reserve : ℝ)
    (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k) :
    IsLeast ((fun added : ℕ → ℝ => requiredCapacity n reserve (fun k => added k - demand k)) ''
        {added | ∀ k < n, 0 ≤ added k ∧ added k ≤ refill k})
      (reserve + maxDrawdown (surplus demand refill) n) := by
  have hlower : ∀ added : ℕ → ℝ, (∀ k < n, 0 ≤ added k ∧ added k ≤ refill k) →
      reserve + maxDrawdown (surplus demand refill) n ≤
        requiredCapacity n reserve (fun k => added k - demand k) := by
    intro added hplan
    obtain ⟨initial, state, hstate⟩ :=
      (free_initial_iff n reserve _ (fun k => added k - demand k)).mpr le_rfl
    exact (exists_supplies_iff hdemand hrefill).mp ⟨initial, added, state, hplan, hstate⟩
  constructor
  · have hfull := fullest_supplies (capacity := reserve + maxDrawdown (surplus demand refill) n)
      (reserve := reserve) hdemand hrefill ((maxDrawdown_le_iff _ n _).mp (by linarith))
    refine ⟨fullestRefill demand refill, hfull.1, le_antisymm ?_ (hlower _ hfull.1)⟩
    exact (free_initial_iff n reserve _ _).mp ⟨_, _, hfull.2⟩
  · rintro _ ⟨added, hplan, rfl⟩
    exact hlower added hplan

/-- Sizing from the pessimistic side is safe: less surplus never needs a smaller store. -/
theorem maxDrawdown_anti {net net' : ℕ → ℝ} (n : ℕ) (h : ∀ k < n, net' k ≤ net k) :
    maxDrawdown net n ≤ maxDrawdown net' n := by
  rw [maxDrawdown_le_iff]
  intro i j hij hj
  refine le_trans ?_ ((maxDrawdown_le_iff net' n _).mp le_rfl i j hij hj)
  induction j, hij using Nat.le_induction with
  | base => linarith
  | succ j hij ih =>
    rw [prefix_succ, prefix_succ]
    linarith [ih (by omega), h j (by omega)]

/-! ### A repeating day -/

section Repeating

variable {net : ℕ → ℝ} {day : ℕ}

theorem cumEnergy_add_day (hper : ∀ k, net (k + day) = net k) (k : ℕ) :
    cumEnergy net (k + day) = cumEnergy net k + cumEnergy net day := by
  induction k with
  | zero => rw [Nat.zero_add, prefix_zero, zero_add]
  | succ k ih =>
    rw [show k + 1 + day = k + day + 1 by omega, prefix_succ, ih, prefix_succ, hper]
    ring

theorem cumEnergy_days (hper : ∀ k, net (k + day) = net k) (m : ℕ) :
    cumEnergy net (m * day) = m * cumEnergy net day := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, cumEnergy_add_day hper, ih]
    push_cast
    ring

/-- If a day does not lose on balance, bounding the runs that start in the first day and last
at most a day bounds every run. -/
theorem drawdown_le_of_day (hday : 0 < day) (hper : ∀ k, net (k + day) = net k)
    (hbal : 0 ≤ cumEnergy net day) {D : ℝ}
    (h : ∀ i < day, ∀ m ≤ day, cumEnergy net i - cumEnergy net (i + m) ≤ D) :
    ∀ j i, i ≤ j → cumEnergy net i - cumEnergy net j ≤ D := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro i hij
    by_cases hi : day ≤ i
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
      obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (hi.trans hij)
      have := ih j' (by omega) i' (by omega)
      rw [cumEnergy_add_day hper, cumEnergy_add_day hper]
      linarith
    · by_cases hj : j ≤ i + day
      · have := h i (by omega) (j - i) (by omega)
        rwa [Nat.add_sub_cancel' hij] at this
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_add_of_le' (show day ≤ j by omega)
        have := ih j' (by omega) i (by omega)
        rw [cumEnergy_add_day hper]
        linarith

/-- **Which runs matter.** The two-day drawdown is decided by the runs that start in the first
day and last at most one day. -/
theorem drawdown_two_days_le_iff (hday : 0 < day) (hper : ∀ k, net (k + day) = net k)
    (hbal : 0 ≤ cumEnergy net day) (D : ℝ) :
    maxDrawdown net (2 * day) ≤ D ↔
      ∀ i < day, ∀ m ≤ day, cumEnergy net i - cumEnergy net (i + m) ≤ D := by
  rw [maxDrawdown_le_iff]
  exact ⟨fun h i hi m hm => h i (i + m) (by omega) (by omega),
    fun h i j hij _ => drawdown_le_of_day hday hper hbal h j i hij⟩

/-- Later days never deepen the worst drawdown of the first two. -/
theorem maxDrawdown_le_two_days (hday : 0 < day) (hper : ∀ k, net (k + day) = net k)
    (hbal : 0 ≤ cumEnergy net day) (n : ℕ) :
    maxDrawdown net n ≤ maxDrawdown net (2 * day) :=
  (maxDrawdown_le_iff net n _).mpr fun i j hij _ => drawdown_le_of_day hday hper hbal
    ((drawdown_two_days_le_iff hday hper hbal _).mp le_rfl) j i hij

/-- After the first day the fullest plan repeats exactly. -/
theorem spillState_add_day (hper : ∀ k, net (k + day) = net k) (hbal : 0 ≤ cumEnergy net day)
    (capacity : ℝ) {k : ℕ} (hk : day ≤ k) :
    spillState net capacity 0 (k + day) = spillState net capacity 0 k := by
  have hzero : 0 ≤ runningHigh net 0 k := by
    simpa using prefix_le_runningHigh net (offset := 0) le_rfl (Nat.zero_le k)
  have hhigh : runningHigh net 0 (k + day) = runningHigh net 0 k + cumEnergy net day := by
    apply le_antisymm
    · rcases runningHigh_attained net 0 (k + day) with he | ⟨i, hi, he⟩
      · rw [he]; linarith
      · rw [he]
        by_cases hid : day ≤ i
        · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hid
          rw [cumEnergy_add_day hper]
          linarith [prefix_le_runningHigh net (offset := 0) le_rfl (show i' ≤ k by omega)]
        · linarith [prefix_le_runningHigh net (offset := 0) le_rfl (show i ≤ k by omega)]
    · rcases runningHigh_attained net 0 k with he | ⟨i, hi, he⟩
      · rw [he, zero_add]
        exact prefix_le_runningHigh net le_rfl (by omega)
      · rw [he, ← cumEnergy_add_day hper]
        exact prefix_le_runningHigh net le_rfl (by omega)
  unfold spillState
  rw [hhigh, cumEnergy_add_day hper]
  ring

/-- **Every day the same.** One plan works on every horizon exactly when a day's refill
capability covers a day's demand and the store covers the maximum drawdown over two days. -/
theorem supplies_forever_iff (hday : 0 < day) (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hdemand : ∀ k, 0 ≤ demand k)
    (hrefill : ∀ k, 0 ≤ refill k) :
    (∃ initial added state, ∀ n, Supplies n reserve capacity initial demand refill added state) ↔
      0 ≤ cumEnergy (surplus demand refill) day ∧
        reserve + maxDrawdown (surplus demand refill) (2 * day) ≤ capacity := by
  have hper : ∀ k, surplus demand refill (k + day) = surplus demand refill k := by
    intro k
    unfold surplus
    rw [hd, hr]
  constructor
  · rintro ⟨initial, added, state, h⟩
    refine ⟨?_, (exists_supplies_iff (fun k _ => hdemand k) (fun k _ => hrefill k)).mp
      ⟨initial, added, state, h _⟩⟩
    by_contra hneg
    have hpos : 0 < -cumEnergy (surplus demand refill) day := by linarith
    obtain ⟨m, hm⟩ := exists_nat_gt
      ((capacity - reserve) / -cumEnergy (surplus demand refill) day)
    rw [div_lt_iff₀ hpos] at hm
    have := (h (m * day)).drawdown_le (Nat.zero_le _) le_rfl
    rw [prefix_zero, cumEnergy_days hper] at this
    linarith
  · rintro ⟨hbal, hcap⟩
    refine ⟨_, _, _, fun n => fullest_supplies (fun k _ => hdemand k) (fun k _ => hrefill k)
      ((maxDrawdown_le_iff _ n _).mp ?_)⟩
    linarith [maxDrawdown_le_two_days hday hper hbal n]

end Repeating

/-! ### Controls -/

/-- One unit is drawn in every period. -/
def steadyDemand : ℕ → ℝ := fun _ => 1

/-- Three units can be added in the middle period of each three-period day, none otherwise. -/
def middayRefill (k : ℕ) : ℝ := if k % 3 = 1 then 3 else 0

/-- The day balances exactly, yet one day suggests a store of 1 and two days show 2: the worst
run crosses midnight. -/
theorem one_day_misses_midnight :
    cumEnergy (surplus steadyDemand middayRefill) 3 = 0 ∧
      maxDrawdown (surplus steadyDemand middayRefill) 3 = 1 ∧
      maxDrawdown (surplus steadyDemand middayRefill) (2 * 3) = 2 := by
  refine ⟨?_, ?_, ?_⟩ <;>
    norm_num [maxDrawdown, runningHigh, cumEnergy, surplus, steadyDemand, middayRefill,
      Finset.sum_range_succ]

/-- Matching daily totals is not enough: this day runs forever exactly from capacity 2. -/
theorem midday_forever_iff (capacity : ℝ) :
    (∃ initial added state,
        ∀ n, Supplies n 0 capacity initial steadyDemand middayRefill added state) ↔
      2 ≤ capacity := by
  rw [supplies_forever_iff (demand := steadyDemand) (refill := middayRefill) (day := 3)
    (by norm_num) (fun _ => rfl)
    (fun k => by simp [middayRefill]) (fun k => by norm_num [steadyDemand])
    (fun k => by unfold middayRefill; split_ifs <;> norm_num),
    one_day_misses_midnight.1, one_day_misses_midnight.2.2]
  simp

/-- `0 ≤ demand` is needed: an inflow that cannot be refused overfills a store of size zero
although its drawdown is zero. -/
theorem forced_inflow_control :
    maxDrawdown (surplus (fun _ => -1) (fun _ => 0)) 1 = 0 ∧
      ¬ ∃ initial added state, Supplies 1 0 0 initial (fun _ => -1) (fun _ => 0) added state := by
  constructor
  · norm_num [maxDrawdown, runningHigh, cumEnergy, surplus]
  · rintro ⟨initial, added, state, hplan, _, hstep, hbounds⟩
    have h1 : state (0 + 1) = state 0 + (added 0 - -1) := hstep 0 (by norm_num)
    have h2 := (hplan 0 (by norm_num)).1
    have h3 := (hbounds 0 (by norm_num)).1
    have h4 := (hbounds 1 le_rfl).2
    norm_num at h1
    linarith

/-- The free starting level is needed: a store of the smallest size that starts empty can fail
in the first period. -/
theorem empty_start_control :
    maxDrawdown (surplus steadyDemand (fun _ => 0)) 1 = 1 ∧
      ¬ ∃ added state, Supplies 1 0 1 0 steadyDemand (fun _ => 0) added state := by
  constructor
  · norm_num [maxDrawdown, runningHigh, cumEnergy, surplus, steadyDemand]
  · rintro ⟨added, state, hplan, h0, hstep, hbounds⟩
    have h1 : state (0 + 1) = state 0 + (added 0 - 1) := hstep 0 (by norm_num)
    have h2 := (hplan 0 (by norm_num)).2
    have h3 := (hbounds 1 le_rfl).1
    norm_num at h1 h2
    linarith

end

end EnergyLib.Storage
