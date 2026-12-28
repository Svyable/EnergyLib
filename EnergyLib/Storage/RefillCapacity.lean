-- SPDX-License-Identifier: 0BSD
import EnergyLib.Storage.PrefixCapacity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Bounds.Basic

/-!
# Smallest store when refilling is a choice

`EnergyLib.Storage.PrefixCapacity` sizes a store for net increments that are prescribed in
advance. Here only the *demand* is prescribed. In period `k` the operator may add any amount
between zero and `refill k` (what the sun, a tariff window or a canal turn allows), and the
store must stay between a reserve and its capacity at every period boundary.

* `runShortfall demand refill i j` is total demand minus total refill capability on `[i, j)`.
* `drawdown` is the recursion `w 0 = 0`, `w (k+1) = max 0 (w k + demand k - refill k)`.
* `exists_supplies_iff`: a plan exists exactly when every run shortfall is at most
  `capacity - reserve`.
* `smallestStore_isLeast`: the least workable capacity is the reserve plus the worst run
  shortfall, and it is attained by the plan that keeps the store as full as possible.
* `smallestStore_isLeast_requiredCapacity`: this is the minimum of the prescribed-schedule
  `requiredCapacity` over all admissible refill schedules.
* `supplies_forever_iff`: for a repeating day the store works forever exactly when the day's
  refill covers the day's demand and the capacity covers the worst run inside **two** days.

## Provenance

The recursion and the two-cycle rule are the classical *sequent peak* procedure of reservoir
engineering (H. A. Thomas and R. P. Burden, 1963), a descendant of the mass curve (W. Rippl,
1883); the same recursion is the Lindley recursion of queueing theory. No priority is claimed
for the formula. This file supplies a machine-checked statement with the refill as a decision,
the matching impossibility direction, and the link to `requiredCapacity`.

## Scope

Lossless store, deterministic demand and refill capability, limits checked at period boundaries.
A fixed per-period loss can be included by adding it to `demand`. Proportional leakage, forecast
error and equipment behavior are not modeled.
-/

namespace EnergyLib.Storage

open scoped BigOperators

noncomputable section

variable {demand refill : ℕ → ℝ}

/-! ### Run shortfalls and the drawdown recursion -/

/-- Total demand minus total refill capability over the periods `i, …, j - 1`. -/
def runShortfall (demand refill : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∑ k ∈ Finset.Ico i j, (demand k - refill k)

@[simp] theorem runShortfall_self (i : ℕ) : runShortfall demand refill i i = 0 := by
  simp [runShortfall]

theorem runShortfall_succ {i j : ℕ} (h : i ≤ j) :
    runShortfall demand refill i (j + 1) =
      runShortfall demand refill i j + (demand j - refill j) := by
  unfold runShortfall
  exact Finset.sum_Ico_succ_top h _

/-- Adjacent runs add. -/
theorem runShortfall_add {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    runShortfall demand refill i j + runShortfall demand refill j k =
      runShortfall demand refill i k := by
  unfold runShortfall
  exact Finset.sum_Ico_consecutive _ hij hjk

/-- How far below full the store sits when it is always refilled as much as possible. -/
def drawdown (demand refill : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max 0 (drawdown demand refill k + demand k - refill k)

@[simp] theorem drawdown_zero : drawdown demand refill 0 = 0 := rfl

theorem drawdown_succ (demand refill : ℕ → ℝ) (k : ℕ) :
    drawdown demand refill (k + 1) =
      max 0 (drawdown demand refill k + demand k - refill k) := rfl

theorem drawdown_nonneg (k : ℕ) : 0 ≤ drawdown demand refill k := by
  cases k with
  | zero => exact le_of_eq drawdown_zero.symm
  | succ k => rw [drawdown_succ]; exact le_max_left _ _

/-- Every run ending at `k` has shortfall at most the drawdown at `k`. -/
theorem runShortfall_le_drawdown {i k : ℕ} (h : i ≤ k) :
    runShortfall demand refill i k ≤ drawdown demand refill k := by
  induction k, h using Nat.le_induction with
  | base => rw [runShortfall_self]; exact drawdown_nonneg i
  | succ k hk ih =>
    rw [runShortfall_succ hk, drawdown_succ]
    exact le_max_of_le_right (by linarith)

/-- The drawdown at `k` is the shortfall of an actual run ending at `k`. -/
theorem exists_runShortfall_eq_drawdown (demand refill : ℕ → ℝ) (k : ℕ) :
    ∃ i ≤ k, runShortfall demand refill i k = drawdown demand refill k := by
  induction k with
  | zero => exact ⟨0, le_rfl, by rw [runShortfall_self, drawdown_zero]⟩
  | succ k ih =>
    obtain ⟨i, hi, he⟩ := ih
    rcases le_total 0 (drawdown demand refill k + demand k - refill k) with h | h
    · refine ⟨i, by omega, ?_⟩
      rw [runShortfall_succ hi, he, drawdown_succ, max_eq_right h]
      ring
    · refine ⟨k + 1, le_rfl, ?_⟩
      rw [runShortfall_self, drawdown_succ, max_eq_left h]

/-- The worst run shortfall inside the first `n` periods; the empty run gives at least zero. -/
def worstShortfall (n : ℕ) (demand refill : ℕ → ℝ) : ℝ :=
  (Finset.range (n + 1)).sup' (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n))
    (drawdown demand refill)

theorem drawdown_le_worstShortfall {n k : ℕ} (h : k ≤ n) :
    drawdown demand refill k ≤ worstShortfall n demand refill :=
  Finset.le_sup' (drawdown demand refill) (Finset.mem_range.mpr (Nat.lt_succ_of_le h))

theorem worstShortfall_le_iff_drawdown {n : ℕ} {x : ℝ} :
    worstShortfall n demand refill ≤ x ↔ ∀ k ≤ n, drawdown demand refill k ≤ x := by
  unfold worstShortfall
  rw [Finset.sup'_le_iff]
  constructor
  · intro h k hk
    exact h k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  · intro h k hk
    exact h k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))

/-- The worst shortfall is bounded exactly when every contiguous run is. -/
theorem worstShortfall_le_iff {n : ℕ} {x : ℝ} :
    worstShortfall n demand refill ≤ x ↔
      ∀ i j, i ≤ j → j ≤ n → runShortfall demand refill i j ≤ x := by
  rw [worstShortfall_le_iff_drawdown]
  constructor
  · intro h i j hij hj
    exact (runShortfall_le_drawdown hij).trans (h j hj)
  · intro h k hk
    obtain ⟨i, hi, he⟩ := exists_runShortfall_eq_drawdown demand refill k
    exact he ▸ h i k hi hk

theorem worstShortfall_nonneg (n : ℕ) : 0 ≤ worstShortfall n demand refill :=
  (drawdown_nonneg 0).trans (drawdown_le_worstShortfall (Nat.zero_le n))

/-- An actual run of periods attains the worst shortfall: this is the stretch that sizes
the store. -/
theorem exists_worst_run (n : ℕ) (demand refill : ℕ → ℝ) :
    ∃ i j, i ≤ j ∧ j ≤ n ∧
      runShortfall demand refill i j = worstShortfall n demand refill := by
  obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1))
    (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero n)) (drawdown demand refill)
  obtain ⟨i, hi, hr⟩ := exists_runShortfall_eq_drawdown demand refill j
  exact ⟨i, j, hi, Nat.le_of_lt_succ (Finset.mem_range.mp hj), hr.trans he.symm⟩

/-! ### Plans that supply the demand -/

/-- An admissible refill schedule: never negative, never above the period's capability. -/
def RefillPlan (n : ℕ) (refill added : ℕ → ℝ) : Prop :=
  ∀ k < n, 0 ≤ added k ∧ added k ≤ refill k

/-- The refill schedule `added` meets `demand` for `n` periods and the resulting trajectory
`state` stays within the store. The trajectory condition is `Feasible` from `PrefixCapacity`. -/
def Supplies (n : ℕ) (reserve capacity initial : ℝ) (demand refill added state : ℕ → ℝ) : Prop :=
  RefillPlan n refill added ∧
    Feasible n reserve capacity initial (fun k => added k - demand k) state

variable {n : ℕ} {reserve capacity initial : ℝ} {added state : ℕ → ℝ}

/-- No plan can beat the run shortfall: across a run the state falls by at least that much. -/
theorem Supplies.state_le_sub_run (h : Supplies n reserve capacity initial demand refill added state)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    state j ≤ state i - runShortfall demand refill i j := by
  induction j, hij using Nat.le_induction with
  | base => rw [runShortfall_self, sub_zero]
  | succ j hij ih =>
    have hstep : state (j + 1) = state j + (added j - demand j) := h.2.2.1 j (by omega)
    have hcap := (h.1 j (by omega)).2
    have hprev := ih (by omega)
    rw [hstep, runShortfall_succ hij]
    linarith

/-- Any workable plan forces every run shortfall to fit between reserve and capacity. -/
theorem Supplies.run_le (h : Supplies n reserve capacity initial demand refill added state)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    runShortfall demand refill i j ≤ capacity - reserve := by
  have h1 := h.state_le_sub_run hij hj
  have h2 := (h.2.2.2 j hj).1
  have h3 := (h.2.2.2 i (hij.trans hj)).2
  linarith

/-- Every workable plan sits at or below the as-full-as-possible trajectory at every boundary. -/
theorem Supplies.state_le_full (h : Supplies n reserve capacity initial demand refill added state)
    {k : ℕ} (hk : k ≤ n) :
    state k ≤ capacity - drawdown demand refill k := by
  obtain ⟨i, hi, he⟩ := exists_runShortfall_eq_drawdown demand refill k
  have h1 := h.state_le_sub_run hi hk
  have h2 := (h.2.2.2 i (hi.trans hk)).2
  rw [he] at h1
  linarith

/-- Refill rule of the as-full-as-possible plan: replace what is missing plus this period's
demand, up to the period's capability. It does not depend on the store's capacity. -/
def fullestRefill (demand refill : ℕ → ℝ) (k : ℕ) : ℝ :=
  min (refill k) (drawdown demand refill k + demand k)

/-- One period of the as-full-as-possible plan. -/
theorem drawdown_succ_eq (demand refill : ℕ → ℝ) (k : ℕ) :
    drawdown demand refill (k + 1) =
      drawdown demand refill k + demand k - fullestRefill demand refill k := by
  rw [drawdown_succ, fullestRefill]
  rcases le_total (refill k) (drawdown demand refill k + demand k) with h | h
  · rw [min_eq_left h, max_eq_right (by linarith)]
  · rw [min_eq_right h, max_eq_left (by linarith)]
    ring

/-- Starting full, keeping the store as full as possible works whenever the worst run fits. -/
theorem fullest_supplies (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k)
    (hfit : worstShortfall n demand refill ≤ capacity - reserve) :
    Supplies n reserve capacity capacity demand refill (fullestRefill demand refill)
      (fun k => capacity - drawdown demand refill k) := by
  refine ⟨fun k hk => ⟨?_, min_le_left _ _⟩, ?_, fun k _ => ?_, fun k hk => ⟨?_, ?_⟩⟩
  · exact le_min (hrefill k hk) (add_nonneg (drawdown_nonneg k) (hdemand k hk))
  · change capacity - drawdown demand refill 0 = capacity
    rw [drawdown_zero, sub_zero]
  · change capacity - drawdown demand refill (k + 1) =
      capacity - drawdown demand refill k + (fullestRefill demand refill k - demand k)
    rw [drawdown_succ_eq]
    ring
  · have := worstShortfall_le_iff_drawdown.mp hfit k hk
    change reserve ≤ capacity - drawdown demand refill k
    linarith
  · have := drawdown_nonneg (demand := demand) (refill := refill) k
    change capacity - drawdown demand refill k ≤ capacity
    linarith

/-- **Exact criterion.** With a free starting level, demand can be met for `n` periods exactly
when the shortfall of every contiguous run of periods fits between reserve and capacity. -/
theorem exists_supplies_iff (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k) :
    (∃ initial added state, Supplies n reserve capacity initial demand refill added state) ↔
      ∀ i j, i ≤ j → j ≤ n → runShortfall demand refill i j ≤ capacity - reserve := by
  constructor
  · rintro ⟨_, _, _, h⟩ i j hij hj
    exact h.run_le hij hj
  · intro h
    exact ⟨_, _, _, fullest_supplies hdemand hrefill (worstShortfall_le_iff.mpr h)⟩

/-- **Exact criterion for a given starting level.** Besides the run condition, the shortfall of
every run that starts at time zero must fit between the reserve and the starting level. -/
theorem exists_supplies_from_iff (hdemand : ∀ k < n, 0 ≤ demand k)
    (hrefill : ∀ k < n, 0 ≤ refill k) :
    (∃ added state, Supplies n reserve capacity initial demand refill added state) ↔
      initial ≤ capacity ∧
        (∀ j ≤ n, runShortfall demand refill 0 j ≤ initial - reserve) ∧
        (∀ i j, i ≤ j → j ≤ n → runShortfall demand refill i j ≤ capacity - reserve) := by
  constructor
  · rintro ⟨added, state, h⟩
    refine ⟨h.2.1 ▸ (h.2.2.2 0 (Nat.zero_le n)).2, fun j hj => ?_, fun i j => h.run_le⟩
    have h1 := h.state_le_sub_run (Nat.zero_le j) hj
    have h2 := (h.2.2.2 j hj).1
    have h3 : state 0 = initial := h.2.1
    linarith
  · rintro ⟨hinit, hzero, hrun⟩
    have hw := worstShortfall_le_iff_drawdown.mp (worstShortfall_le_iff.mpr hrun)
    let s : ℕ → ℝ := fun k =>
      min (capacity - drawdown demand refill k) (initial - runShortfall demand refill 0 k)
    have hs : ∀ k, s (k + 1) = min capacity (s k + refill k - demand k) := by
      intro k
      change min (capacity - drawdown demand refill (k + 1))
          (initial - runShortfall demand refill 0 (k + 1)) =
        min capacity (min (capacity - drawdown demand refill k)
          (initial - runShortfall demand refill 0 k) + refill k - demand k)
      rw [drawdown_succ, runShortfall_succ (Nat.zero_le k)]
      rcases le_total 0 (drawdown demand refill k + demand k - refill k) with h | h
      · rw [max_eq_right h]
        rcases le_total (capacity - drawdown demand refill k)
            (initial - runShortfall demand refill 0 k) with h' | h'
        · rw [min_eq_left h', min_eq_left (by linarith), min_eq_right (by linarith)]
          ring
        · rw [min_eq_right h', min_eq_right (by linarith), min_eq_right (by linarith)]
          ring
      · rw [max_eq_left h, sub_zero]
        rcases le_total (capacity - drawdown demand refill k)
            (initial - runShortfall demand refill 0 k) with h' | h'
        · rw [min_eq_left h', min_eq_left (by linarith), min_eq_left (by linarith)]
        · rw [min_eq_right h']
          congr 1
          ring
    have hsC : ∀ k, s k ≤ capacity := fun k =>
      (min_le_left _ _).trans (by linarith [drawdown_nonneg (demand := demand) (refill := refill) k])
    refine ⟨fun k => s (k + 1) - s k + demand k, s, fun k hk => ⟨?_, ?_⟩, ?_, fun k _ => ?_,
      fun k hk => ⟨?_, hsC k⟩⟩
    · change 0 ≤ s (k + 1) - s k + demand k
      have h1 := hsC k
      have h2 := hdemand k hk
      have h3 := hrefill k hk
      rw [hs k]
      rcases le_total capacity (s k + refill k - demand k) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith
    · change s (k + 1) - s k + demand k ≤ refill k
      have := (hs k).le.trans (min_le_right _ _)
      linarith
    · change min (capacity - drawdown demand refill 0)
        (initial - runShortfall demand refill 0 0) = initial
      rw [drawdown_zero, runShortfall_self, sub_zero, sub_zero, min_eq_right hinit]
    · change s (k + 1) = s k + (s (k + 1) - s k + demand k - demand k)
      ring
    · exact le_min (by linarith [hw k hk]) (by linarith [hzero k hk])

/-! ### The smallest store -/

/-- Reserve plus the worst run shortfall. -/
def smallestStore (n : ℕ) (reserve : ℝ) (demand refill : ℕ → ℝ) : ℝ :=
  reserve + worstShortfall n demand refill

/-- **Smallest store.** `smallestStore` works, and nothing smaller does, whatever the starting
level and whatever the refill schedule. -/
theorem smallestStore_isLeast (n : ℕ) (reserve : ℝ)
    (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k) :
    IsLeast {capacity | ∃ initial added state,
        Supplies n reserve capacity initial demand refill added state}
      (smallestStore n reserve demand refill) := by
  constructor
  · exact ⟨_, _, _, fullest_supplies hdemand hrefill (by unfold smallestStore; linarith)⟩
  · rintro capacity ⟨_, _, _, h⟩
    have := worstShortfall_le_iff.mpr (fun i j => h.run_le (i := i) (j := j))
    unfold smallestStore
    linarith

/-- **Link to the prescribed-schedule theorem.** The smallest store is the minimum of
`requiredCapacity` over all admissible refill schedules, and that minimum is attained. -/
theorem smallestStore_isLeast_requiredCapacity (n : ℕ) (reserve : ℝ)
    (hdemand : ∀ k < n, 0 ≤ demand k) (hrefill : ∀ k < n, 0 ≤ refill k) :
    IsLeast ((fun added => requiredCapacity n reserve (fun k => added k - demand k)) ''
        {added | RefillPlan n refill added})
      (smallestStore n reserve demand refill) := by
  have hlower : ∀ added, RefillPlan n refill added → smallestStore n reserve demand refill ≤
      requiredCapacity n reserve (fun k => added k - demand k) := by
    intro added hplan
    obtain ⟨initial, state, hstate⟩ :=
      (free_initial_iff n reserve _ (fun k => added k - demand k)).mpr le_rfl
    exact (smallestStore_isLeast n reserve hdemand hrefill).2 ⟨initial, added, state, hplan, hstate⟩
  constructor
  · have hfull : Supplies n reserve (smallestStore n reserve demand refill) _ demand refill _ _ :=
      fullest_supplies hdemand hrefill (by unfold smallestStore; linarith)
    refine ⟨fullestRefill demand refill, hfull.1, le_antisymm ?_ (hlower _ hfull.1)⟩
    exact (free_initial_iff n reserve _ _).mp ⟨_, _, hfull.2⟩
  · rintro _ ⟨added, hplan, rfl⟩
    exact hlower added hplan

/-- Overestimating demand and underestimating refill capability can only enlarge the store, so
sizing from the pessimistic side of a measurement band is safe for everything inside the band. -/
theorem smallestStore_mono {demand' refill' : ℕ → ℝ} (n : ℕ) (reserve : ℝ)
    (hdemand : ∀ k < n, demand k ≤ demand' k) (hrefill : ∀ k < n, refill' k ≤ refill k) :
    smallestStore n reserve demand refill ≤ smallestStore n reserve demand' refill' := by
  have hw : ∀ k ≤ n, drawdown demand refill k ≤ drawdown demand' refill' k := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
      intro hk
      rw [drawdown_succ, drawdown_succ]
      exact max_le_max le_rfl
        (by linarith [ih (by omega), hdemand k (by omega), hrefill k (by omega)])
  have := worstShortfall_le_iff_drawdown.mpr
    (fun k hk => (hw k hk).trans (drawdown_le_worstShortfall (n := n) hk))
  unfold smallestStore
  linarith

/-! ### A repeating day -/

section Repeating

variable {day : ℕ}

/-- Shifting a run by one whole day adds one day's balance to its end point. -/
theorem runShortfall_zero_add_day (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (k : ℕ) :
    runShortfall demand refill 0 (k + day) =
      runShortfall demand refill 0 k + runShortfall demand refill 0 day := by
  induction k with
  | zero => rw [Nat.zero_add, runShortfall_self, zero_add]
  | succ k ih =>
    rw [show k + 1 + day = k + day + 1 by omega, runShortfall_succ (Nat.zero_le _), ih,
      runShortfall_succ (Nat.zero_le _), hd, hr]
    ring

/-- Over `m` whole days the balance is `m` times one day's balance. -/
theorem runShortfall_zero_days (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (m : ℕ) :
    runShortfall demand refill 0 (m * day) = m * runShortfall demand refill 0 day := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, runShortfall_zero_add_day hd hr, ih]
    push_cast
    ring

/-- From the second day on, the as-full-as-possible plan repeats exactly, provided the day's
refill capability covers the day's demand. -/
theorem drawdown_add_day (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hbal : runShortfall demand refill 0 day ≤ 0)
    {k : ℕ} (hk : day ≤ k) :
    drawdown demand refill (k + day) = drawdown demand refill k := by
  have hrun : ∀ {i j}, i ≤ j → runShortfall demand refill i j =
      runShortfall demand refill 0 j - runShortfall demand refill 0 i := by
    intro i j hij
    linarith [runShortfall_add (demand := demand) (refill := refill) (Nat.zero_le i) hij]
  apply le_antisymm
  · obtain ⟨i, hi, he⟩ := exists_runShortfall_eq_drawdown demand refill (k + day)
    rw [← he, hrun hi, runShortfall_zero_add_day hd hr]
    by_cases hid : day ≤ i
    · obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hid
      have hi' : i' ≤ k := by omega
      have := runShortfall_le_drawdown (demand := demand) (refill := refill) hi'
      rw [hrun hi'] at this
      rw [runShortfall_zero_add_day hd hr]
      linarith
    · have hi' : i ≤ k := by omega
      have := runShortfall_le_drawdown (demand := demand) (refill := refill) hi'
      rw [hrun hi'] at this
      linarith
  · obtain ⟨i, hi, he⟩ := exists_runShortfall_eq_drawdown demand refill k
    have hshift := runShortfall_le_drawdown (demand := demand) (refill := refill)
      (Nat.add_le_add_right hi day)
    rw [hrun (Nat.add_le_add_right hi day), runShortfall_zero_add_day hd hr,
      runShortfall_zero_add_day hd hr] at hshift
    rw [← he, hrun hi]
    linarith

/-- Two days are enough to see the worst drawdown of a balanced repeating day. -/
theorem drawdown_le_twoDay (hday : 0 < day) (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hbal : runShortfall demand refill 0 day ≤ 0) (k : ℕ) :
    drawdown demand refill k ≤ worstShortfall (2 * day) demand refill := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 2 * day
    · exact drawdown_le_worstShortfall hk
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show day ≤ k by omega)
      rw [drawdown_add_day hd hr hbal (by omega)]
      exact ih m (by omega)

/-- **Repeating day.** One plan meets the demand on every horizon exactly when the day's refill
capability covers the day's demand and the store covers the worst run inside two days. -/
theorem supplies_forever_iff (hday : 0 < day) (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hdemand : ∀ k, 0 ≤ demand k)
    (hrefill : ∀ k, 0 ≤ refill k) :
    (∃ initial added state,
        ∀ n, Supplies n reserve capacity initial demand refill added state) ↔
      runShortfall demand refill 0 day ≤ 0 ∧
        smallestStore (2 * day) reserve demand refill ≤ capacity := by
  constructor
  · rintro ⟨initial, added, state, h⟩
    constructor
    · by_contra hneg
      have hpos : 0 < runShortfall demand refill 0 day := lt_of_not_ge hneg
      obtain ⟨m, hm⟩ := exists_nat_gt ((capacity - reserve) / runShortfall demand refill 0 day)
      have h1 := (h (m * day)).run_le (Nat.zero_le _) le_rfl
      rw [runShortfall_zero_days hd hr] at h1
      rw [div_lt_iff₀ hpos] at hm
      linarith
    · exact (smallestStore_isLeast (2 * day) reserve (fun k _ => hdemand k)
        (fun k _ => hrefill k)).2 ⟨initial, added, state, h (2 * day)⟩
  · rintro ⟨hbal, hfit⟩
    refine ⟨capacity, fullestRefill demand refill, fun k => capacity - drawdown demand refill k,
      fun n => fullest_supplies (fun k _ => hdemand k) (fun k _ => hrefill k) ?_⟩
    apply worstShortfall_le_iff_drawdown.mpr
    intro k _
    have := drawdown_le_twoDay hday hd hr hbal k
    unfold smallestStore at hfit
    linarith

/-- From the second day on, the as-full-as-possible refill schedule repeats too. -/
theorem fullestRefill_add_day (hd : ∀ k, demand (k + day) = demand k)
    (hr : ∀ k, refill (k + day) = refill k) (hbal : runShortfall demand refill 0 day ≤ 0)
    {k : ℕ} (hk : day ≤ k) :
    fullestRefill demand refill (k + day) = fullestRefill demand refill k := by
  unfold fullestRefill
  rw [hd, hr, drawdown_add_day hd hr hbal hk]

end Repeating

/-! ### Worked day and dropped-assumption controls -/

/-- A steady draw of one unit per period. -/
def steadyDemand (_ : ℕ) : ℝ := 1

/-- A three-period day in which refilling is possible only in the middle period. -/
def middayRefill (peak : ℝ) (k : ℕ) : ℝ := if k % 3 = 1 then peak else 0

theorem midday_drawdown (peak : ℝ) (hpeak : 3 ≤ peak) :
    drawdown steadyDemand (middayRefill peak) 1 = 1 ∧
      drawdown steadyDemand (middayRefill peak) 2 = 0 ∧
      drawdown steadyDemand (middayRefill peak) 3 = 1 ∧
      drawdown steadyDemand (middayRefill peak) 4 = 2 ∧
      drawdown steadyDemand (middayRefill peak) 5 = 0 ∧
      drawdown steadyDemand (middayRefill peak) 6 = 1 := by
  have h1 : drawdown steadyDemand (middayRefill peak) 1 = 1 := by
    rw [drawdown_succ, drawdown_zero]; norm_num [steadyDemand, middayRefill]
  have h2 : drawdown steadyDemand (middayRefill peak) 2 = 0 := by
    rw [drawdown_succ, h1]
    exact max_eq_left (by norm_num [steadyDemand, middayRefill]; linarith)
  have h3 : drawdown steadyDemand (middayRefill peak) 3 = 1 := by
    rw [drawdown_succ, h2]; norm_num [steadyDemand, middayRefill]
  have h4 : drawdown steadyDemand (middayRefill peak) 4 = 2 := by
    rw [drawdown_succ, h3]; norm_num [steadyDemand, middayRefill]
  have h5 : drawdown steadyDemand (middayRefill peak) 5 = 0 := by
    rw [drawdown_succ, h4]
    exact max_eq_left (by norm_num [steadyDemand, middayRefill]; linarith)
  have h6 : drawdown steadyDemand (middayRefill peak) 6 = 1 := by
    rw [drawdown_succ, h5]; norm_num [steadyDemand, middayRefill]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-- Looking at a single day gives one unit of storage. -/
theorem midday_oneDay (peak : ℝ) (hpeak : 3 ≤ peak) :
    smallestStore 3 0 steadyDemand (middayRefill peak) = 1 := by
  obtain ⟨h1, h2, h3, -, -, -⟩ := midday_drawdown peak hpeak
  have hle : worstShortfall 3 steadyDemand (middayRefill peak) ≤ 1 := by
    apply worstShortfall_le_iff_drawdown.mpr
    intro k hk
    interval_cases k
    · rw [drawdown_zero]; norm_num
    · exact h1.le
    · rw [h2]; norm_num
    · exact h3.le
  have hge := drawdown_le_worstShortfall (demand := steadyDemand) (refill := middayRefill peak)
    (show 1 ≤ 3 by norm_num)
  rw [h1] at hge
  unfold smallestStore
  linarith

/-- The repeating day needs two units: the worst run crosses midnight. -/
theorem midday_twoDay (peak : ℝ) (hpeak : 3 ≤ peak) :
    smallestStore (2 * 3) 0 steadyDemand (middayRefill peak) = 2 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := midday_drawdown peak hpeak
  have hle : worstShortfall (2 * 3) steadyDemand (middayRefill peak) ≤ 2 := by
    apply worstShortfall_le_iff_drawdown.mpr
    intro k hk
    interval_cases k
    · rw [drawdown_zero]; norm_num
    · rw [h1]; norm_num
    · rw [h2]; norm_num
    · rw [h3]; norm_num
    · exact h4.le
    · rw [h5]; norm_num
    · rw [h6]; norm_num
  have hge := drawdown_le_worstShortfall (demand := steadyDemand) (refill := middayRefill peak)
    (show 4 ≤ 2 * 3 by norm_num)
  rw [h4] at hge
  unfold smallestStore
  linarith

/-- **Control: daily balance is not enough.** Demand and refill capability both total three units
a day, yet a store that passes the single-day check fails when the day repeats. -/
theorem daily_balance_not_sufficient :
    runShortfall steadyDemand (middayRefill 3) 0 3 = 0 ∧
      smallestStore 3 0 steadyDemand (middayRefill 3) = 1 ∧
      ¬ ∃ initial added state,
        ∀ n, Supplies n 0 1 initial steadyDemand (middayRefill 3) added state := by
  refine ⟨?_, midday_oneDay 3 le_rfl, ?_⟩
  · change runShortfall steadyDemand (middayRefill 3) 0 (0 + 1 + 1 + 1) = 0
    rw [runShortfall_succ (by norm_num), runShortfall_succ (by norm_num),
      runShortfall_succ (by norm_num), runShortfall_self]
    norm_num [steadyDemand, middayRefill]
  · rintro ⟨initial, added, state, h⟩
    have h1 := (smallestStore_isLeast (demand := steadyDemand) (refill := middayRefill 3) (2 * 3) 0
      (fun _ _ => by norm_num [steadyDemand])
      (fun k _ => by unfold middayRefill; split_ifs <;> norm_num)).2 ⟨initial, added, state, h (2 * 3)⟩
    rw [midday_twoDay 3 le_rfl] at h1
    norm_num at h1

/-- **Control: refilling must be optional.** With capability nine in the middle period, a refill
that always runs flat out needs at least eight units of storage; choosing when to stop needs one. -/
theorem always_on_needs_more :
    smallestStore 3 0 steadyDemand (middayRefill 9) = 1 ∧
      8 ≤ requiredCapacity 3 0 (fun k => middayRefill 9 k - steadyDemand k) := by
  refine ⟨midday_oneDay 9 (by norm_num), ?_⟩
  have h1 := (prefix_mem_interval (n := 3) (k := 1)
    (fun k => middayRefill 9 k - steadyDemand k) (by norm_num)).1
  have h2 := (prefix_mem_interval (n := 3) (k := 2)
    (fun k => middayRefill 9 k - steadyDemand k) (by norm_num)).2
  have c1 : cumEnergy (fun k => middayRefill 9 k - steadyDemand k) 1 = -1 := by
    norm_num [cumEnergy, Finset.sum_range_succ, middayRefill, steadyDemand]
  have c2 : cumEnergy (fun k => middayRefill 9 k - steadyDemand k) 2 = 7 := by
    norm_num [cumEnergy, Finset.sum_range_succ, middayRefill, steadyDemand]
  rw [c1] at h1
  rw [c2] at h2
  unfold requiredCapacity
  linarith

/-- **Control: demand must be nonnegative.** One unit of forced inflow into a full store of size
zero breaks feasibility although every run shortfall is at most zero. -/
theorem negative_demand_control :
    (∀ i j, i ≤ j → j ≤ 1 → runShortfall (fun _ => -1) (fun _ => 0) i j ≤ (0 : ℝ) - 0) ∧
      ¬ ∃ initial added state, Supplies 1 0 0 initial (fun _ => -1) (fun _ => 0) added state := by
  constructor
  · intro i j _ _
    unfold runShortfall
    simp
  · rintro ⟨initial, added, state, hplan, hinit, hstep, hbound⟩
    have h1 := hplan 0 (by norm_num)
    have h2 : state (0 + 1) = state 0 + (added 0 - -1) := hstep 0 (by norm_num)
    have h3 := hbound 0 (by norm_num)
    have h4 := hbound (0 + 1) (by norm_num)
    linarith [h1.1, h3.1, h4.2]

/-- **Control: the starting level matters.** Every run fits a store of size one, but starting
empty the first unit of demand cannot be met. -/
theorem empty_start_control :
    (∃ initial added state, Supplies 1 0 1 initial (fun _ => 1) (fun _ => 0) added state) ∧
      ¬ ∃ added state, Supplies 1 0 1 0 (fun _ => 1) (fun _ => 0) added state := by
  constructor
  · apply (exists_supplies_iff (fun _ _ => zero_le_one) (fun _ _ => le_rfl)).mpr
    intro i j hij hj
    have : j - i ≤ 1 := by omega
    have hc : ((j - i : ℕ) : ℝ) ≤ 1 := by exact_mod_cast this
    simpa [runShortfall] using hc
  · rintro ⟨added, state, h⟩
    have h1 := h.state_le_sub_run (Nat.zero_le 1) le_rfl
    have h2 := (h.2.2.2 1 le_rfl).1
    have h3 : state 0 = 0 := h.2.1
    norm_num [runShortfall] at h1
    linarith

end

end EnergyLib.Storage
