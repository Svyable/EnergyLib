/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Storage.PrefixCapacity

/-!
# Lossless storage with optional spill of positive increments

Here net increments are prescribed, but any part of a positive increment may
be spilled. Negative increments must be served in full. The exact capacity
is the largest *chronological* prefix drawdown, rather than the full range
of prefix sums. This is an ideal lossless discrete boundary-state model:
there is no cyclic return, leakage, power limit, pricing or dispatch choice.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

/-- An optional spill may discard part of a positive net inflow, never a
required negative withdrawal. -/
def SpillFeasible (n : ℕ) (reserve capacity initial : ℝ)
    (net spill state : ℕ → ℝ) : Prop :=
  state 0 = initial ∧
    (∀ k < n, state (k + 1) = state k + net k - spill k) ∧
    (∀ k < n, 0 ≤ spill k ∧ spill k ≤ max 0 (net k)) ∧
    (∀ k ≤ n, reserve ≤ state k ∧ state k ≤ capacity)

/-- Running high-water mark of cumulative signed increments, including an
initial offset (the unused storage capacity). -/
def runningHigh (net : ℕ → ℝ) (offset : ℝ) : ℕ → ℝ
  | 0 => offset
  | k + 1 => max (runningHigh net offset k) (cumEnergy net (k + 1))

theorem prefix_le_runningHigh (net : ℕ → ℝ) {offset : ℝ} (hoff : 0 ≤ offset)
    {i j : ℕ} (hij : i ≤ j) : cumEnergy net i ≤ runningHigh net offset j := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simpa [hi, runningHigh] using hoff
  | succ j ih =>
    rw [runningHigh]
    by_cases hi : i = j + 1
    · rw [hi]
      exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

/-- The running high is either the opening offset or a genuinely attained
prefix value; no compactness approximation is needed. -/
theorem runningHigh_attained (net : ℕ → ℝ) (offset : ℝ) (j : ℕ) :
    runningHigh net offset j = offset ∨
      ∃ i ≤ j, runningHigh net offset j = cumEnergy net i := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    rw [runningHigh]
    rcases le_total (cumEnergy net (j + 1)) (runningHigh net offset j) with h | h
    · rw [max_eq_left h]
      rcases ih with he | ⟨i, hi, he⟩
      · exact Or.inl he
      · exact Or.inr ⟨i, by omega, he⟩
    · rw [max_eq_right h]
      exact Or.inr ⟨j + 1, le_rfl, rfl⟩

/-- Greedy retained state: initial unused capacity is the starting high-water
offset, and excess positive inflow is spilled immediately. -/
def spillState (net : ℕ → ℝ) (capacity offset : ℝ) (k : ℕ) : ℝ :=
  capacity + cumEnergy net k - runningHigh net offset k

def greedySpill (net : ℕ → ℝ) (offset : ℝ) (k : ℕ) : ℝ :=
  max 0 (cumEnergy net (k + 1) - runningHigh net offset k)

theorem greedySpill_bounds (net : ℕ → ℝ) {offset : ℝ} (hoff : 0 ≤ offset) (k : ℕ) :
    0 ≤ greedySpill net offset k ∧ greedySpill net offset k ≤ max 0 (net k) := by
  unfold greedySpill
  refine ⟨le_max_left _ _, max_le (le_max_left _ _) ?_⟩
  have h := prefix_le_runningHigh net hoff (i := k) (j := k) le_rfl
  rw [prefix_succ]
  have hn := le_max_right (0 : ℝ) (net k)
  linarith

theorem spillState_succ (net : ℕ → ℝ) (capacity offset : ℝ) (k : ℕ) :
    spillState net capacity offset (k + 1) =
      spillState net capacity offset k + net k - greedySpill net offset k := by
  unfold spillState greedySpill
  rw [runningHigh]
  rcases le_total (cumEnergy net (k + 1)) (runningHigh net offset k) with h | h
  · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h), prefix_succ]
    ring
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h), prefix_succ]
    ring

/-- The closed-form state is exactly the greedy clipping update. -/
theorem spillState_clip (net : ℕ → ℝ) (capacity offset : ℝ) (k : ℕ) :
    spillState net capacity offset (k + 1) =
      min capacity (spillState net capacity offset k + net k) := by
  unfold spillState
  rw [runningHigh]
  rcases le_total (cumEnergy net (k + 1)) (runningHigh net offset k) with h | h
  · rw [prefix_succ] at h
    have hclip : capacity + cumEnergy net k - runningHigh net offset k + net k ≤ capacity := by
      linarith
    rw [prefix_succ, max_eq_left h, min_eq_right hclip]
    ring
  · rw [prefix_succ] at h
    have hclip : capacity ≤ capacity + cumEnergy net k - runningHigh net offset k + net k := by
      linarith
    rw [prefix_succ, max_eq_right h, min_eq_left hclip]
    ring

/-- The state ledger after any number of periods accounts for cumulative spill. -/
theorem spill_balance {n : ℕ} {reserve capacity initial : ℝ} {net spill state : ℕ → ℝ}
    (h : SpillFeasible n reserve capacity initial net spill state) :
    ∀ k ≤ n, state k = initial + cumEnergy net k - cumEnergy spill k := by
  intro k
  induction k with
  | zero => intro _; simpa using h.1
  | succ k ih =>
    intro hk
    rw [h.2.1 k (by omega), ih (by omega), prefix_succ, prefix_succ]
    ring

/-- Every feasible trajectory pays every chronological drawdown: no spilled
inflow can later be recovered to pay the withdrawals. -/
theorem spill_interval_le {n : ℕ} {reserve capacity initial : ℝ} {net spill state : ℕ → ℝ}
    (h : SpillFeasible n reserve capacity initial net spill state)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    state j ≤ state i + cumEnergy net j - cumEnergy net i := by
  induction j with
  | zero =>
    have hi : i = 0 := by omega
    simp [hi]
  | succ j ih =>
    by_cases hi : i = j + 1
    · rw [hi]
      linarith
    · rw [h.2.1 j (by omega), prefix_succ]
      have hprev := ih (by omega) (by omega)
      have hs := (h.2.2.1 j (by omega)).1
      linarith

/-- Exact fixed-initial criterion. Prefix losses must fit the opening reserve,
and every chronological drawdown must fit the usable capacity. -/
theorem spill_fixed_initial_iff (n : ℕ) (reserve capacity initial : ℝ) (net : ℕ → ℝ) :
    (∃ spill state, SpillFeasible n reserve capacity initial net spill state) ↔
      initial ≤ capacity ∧
      (∀ j ≤ n, reserve ≤ initial + cumEnergy net j) ∧
      (∀ i j, i ≤ j → j ≤ n → cumEnergy net i - cumEnergy net j ≤ capacity - reserve) := by
  constructor
  · rintro ⟨spill, state, h⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← h.1]
      exact (h.2.2.2 0 (by omega)).2
    · intro j hj
      have hb := (h.2.2.2 j hj).1
      have hi := spill_interval_le h (i := 0) (j := j) (by omega) hj
      rw [h.1, prefix_zero] at hi
      linarith
    · intro i j hij hj
      have hi := (h.2.2.2 i (by omega)).2
      have hlow := (h.2.2.2 j hj).1
      have hline := spill_interval_le h hij hj
      linarith
  · rintro ⟨hinit, hpref, hdraw⟩
    let offset := capacity - initial
    have hoff : 0 ≤ offset := sub_nonneg.mpr hinit
    refine ⟨greedySpill net offset, spillState net capacity offset, ?_, ?_, ?_, ?_⟩
    · simp [spillState, runningHigh, offset]
    · intro k _
      exact spillState_succ net capacity offset k
    · intro k _
      exact greedySpill_bounds net hoff k
    · intro j hj
      unfold spillState
      refine ⟨?_, ?_⟩
      · rcases runningHigh_attained net offset j with he | ⟨i, hi, he⟩
        · rw [he]
          have := hpref j hj
          dsimp [offset]
          linarith
        · rw [he]
          have := hdraw i j hi hj
          linarith
      · have := prefix_le_runningHigh net hoff (i := j) (j := j) le_rfl
        linarith

/-- Exact free-initial criterion, attained by starting full and greedy spill. -/
theorem spill_free_initial_iff (n : ℕ) (reserve capacity : ℝ) (net : ℕ → ℝ) :
    (∃ initial spill state, SpillFeasible n reserve capacity initial net spill state) ↔
      reserve ≤ capacity ∧
      (∀ i j, i ≤ j → j ≤ n → cumEnergy net i - cumEnergy net j ≤ capacity - reserve) := by
  constructor
  · rintro ⟨initial, spill, state, h⟩
    have hb := h.2.2.2 0 (by omega)
    exact ⟨hb.1.trans hb.2, ((spill_fixed_initial_iff n reserve capacity initial net).mp
      ⟨spill, state, h⟩).2.2⟩
  · rintro ⟨_, hdraw⟩
    refine ⟨capacity, (spill_fixed_initial_iff n reserve capacity capacity net).mpr
      ⟨le_rfl, ?_, hdraw⟩⟩
    intro j hj
    have hh := hdraw 0 j (by omega) hj
    rw [prefix_zero] at hh
    linarith

/-- At fixed initialization, the greedy spill trajectory is pointwise maximal. -/
theorem spillState_maximal_fixed {n : ℕ} {reserve capacity initial : ℝ}
    {net spill state : ℕ → ℝ}
    (h : SpillFeasible n reserve capacity initial net spill state) {j : ℕ} (hj : j ≤ n) :
    state j ≤ spillState net capacity (capacity - initial) j := by
  unfold spillState
  rcases runningHigh_attained net (capacity - initial) j with he | ⟨i, hi, he⟩
  · have hh := spill_interval_le h (i := 0) (j := j) (by omega) hj
    rw [h.1, prefix_zero] at hh
    rw [he]
    linarith
  · have hh := spill_interval_le h hi hj
    have hb := (h.2.2.2 i (by omega)).2
    rw [he]
    linarith

/-- Starting full and spilling minimally yields the maximal possible retained
state, pointwise on the finite horizon. -/
theorem spillState_maximal {n : ℕ} {reserve capacity initial : ℝ} {net spill state : ℕ → ℝ}
    (h : SpillFeasible n reserve capacity initial net spill state) {j : ℕ} (hj : j ≤ n) :
    state j ≤ spillState net capacity 0 j := by
  unfold spillState
  rcases runningHigh_attained net 0 j with he | ⟨i, hi, he⟩
  · have hh := spill_interval_le h (i := 0) (j := j) (by omega) hj
    have hb := (h.2.2.2 0 (by omega)).2
    rw [prefix_zero] at hh
    rw [he]
    linarith
  · have hh := spill_interval_le h hi hj
    have hb := (h.2.2.2 i (by omega)).2
    rw [he]
    linarith

/-- Maximum chronological drawdown, computed online from native prefix sums. -/
def maxDrawdown (net : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (maxDrawdown net k)
      (runningHigh net 0 (k + 1) - cumEnergy net (k + 1))

/-- Every bound on drawdowns is exactly a bound on their computed maximum. -/
theorem maxDrawdown_le_iff (net : ℕ → ℝ) (n : ℕ) (D : ℝ) :
    maxDrawdown net n ≤ D ↔
      ∀ i j, i ≤ j → j ≤ n → cumEnergy net i - cumEnergy net j ≤ D := by
  induction n with
  | zero =>
    constructor
    · intro h i j hij hj
      have hi : i = 0 := by omega
      have hj' : j = 0 := by omega
      simpa [hi, hj', maxDrawdown] using h
    · intro h
      have hh := h 0 0 le_rfl le_rfl
      simpa [maxDrawdown] using hh
  | succ n ih =>
    rw [maxDrawdown, max_le_iff, ih]
    constructor
    · rintro ⟨hp, hl⟩ i j hij hj
      by_cases hji : j = n + 1
      · rw [hji] at hij ⊢
        have hpref := prefix_le_runningHigh net (offset := 0) le_rfl hij
        linarith
      · exact hp i j hij (by omega)
    · intro h
      refine ⟨fun i j hij hj => h i j hij (by omega), ?_⟩
      rcases runningHigh_attained net 0 (n + 1) with he | ⟨i, hi, he⟩
      · rw [he, ← prefix_zero net]
        exact h 0 (n + 1) (by omega) le_rfl
      · rw [he]
        exact h i (n + 1) hi le_rfl

theorem maxDrawdown_attained (net : ℕ → ℝ) (n : ℕ) :
    ∃ i j, i ≤ j ∧ j ≤ n ∧ maxDrawdown net n = cumEnergy net i - cumEnergy net j := by
  induction n with
  | zero => exact ⟨0, 0, le_rfl, le_rfl, by simp [maxDrawdown]⟩
  | succ n ih =>
    rw [maxDrawdown]
    rcases le_total (runningHigh net 0 (n + 1) - cumEnergy net (n + 1))
        (maxDrawdown net n) with h | h
    · rw [max_eq_left h]
      obtain ⟨i, j, hij, hj, he⟩ := ih
      exact ⟨i, j, hij, by omega, he⟩
    · rw [max_eq_right h]
      rcases runningHigh_attained net 0 (n + 1) with he | ⟨i, hi, he⟩
      · exact ⟨0, n + 1, by omega, le_rfl, by rw [he, prefix_zero]⟩
      · exact ⟨i, n + 1, hi, le_rfl, by rw [he]⟩

/-- Exact minimum capacity including reserve. This is sharp even when the
ordinary (no-spill) prefix range is strictly larger. -/
theorem spill_capacity_iff (n : ℕ) (reserve capacity : ℝ) (net : ℕ → ℝ) :
    (∃ initial spill state, SpillFeasible n reserve capacity initial net spill state) ↔
      reserve + maxDrawdown net n ≤ capacity := by
  rw [spill_free_initial_iff, ← maxDrawdown_le_iff]
  have h : 0 ≤ maxDrawdown net n := by
    have hh := (maxDrawdown_le_iff net n (maxDrawdown net n)).mp le_rfl 0 0 le_rfl (by omega)
    simpa using hh
  constructor
  · rintro ⟨_, hd⟩
    linarith
  · intro hc
    exact ⟨by linarith, by linarith⟩

/-- The computed exact minimum is feasible, not only an infimum. -/
theorem spill_minimum_capacity_attained (n : ℕ) (reserve : ℝ) (net : ℕ → ℝ) :
    ∃ initial spill state, SpillFeasible n reserve (reserve + maxDrawdown net n)
      initial net spill state :=
  (spill_capacity_iff n reserve _ net).mpr le_rfl

/-- Optional spill makes a monotonically charging schedule require no spare
capacity, despite its generally positive full prefix range. -/
theorem positive_schedule_zero_spare (n : ℕ) (reserve : ℝ) :
    ∃ initial spill state, SpillFeasible n reserve reserve initial (fun _ => 1) spill state := by
  refine ⟨reserve, fun _ => 1, fun _ => reserve, ?_, ?_, ?_, ?_⟩
  · rfl
  · intro k _
    ring
  · intro k _
    norm_num
  · intro k _
    exact ⟨le_rfl, le_rfl⟩

/-- Without spill, the same unit-inflow schedule requires all n units of
usable capacity, even with free initialization. -/
theorem positive_schedule_no_spill_capacity (n : ℕ) (reserve : ℝ) :
    requiredCapacity n reserve (fun _ => 1) = reserve + (n : ℝ) := by
  have hpref (k : ℕ) : cumEnergy (fun _ => 1) k = (k : ℝ) := by
    simp [cumEnergy]
  have hmin : minPrefix n (fun _ => 1) = 0 := by
    apply le_antisymm
    · simpa using (prefix_mem_interval (fun _ => 1) (k := 0) (n := n) (by omega)).1
    · obtain ⟨k, hk, he⟩ := minPrefix_attained n (fun _ => 1)
      rw [← he, hpref]
      positivity
  have hmax : maxPrefix n (fun _ => 1) = (n : ℝ) := by
    apply le_antisymm
    · obtain ⟨k, hk, he⟩ := maxPrefix_attained n (fun _ => 1)
      rw [← he, hpref]
      exact_mod_cast hk
    · have h := (prefix_mem_interval (fun _ => 1) (k := n) (n := n) le_rfl).2
      rw [hpref] at h
      exact h
  rw [requiredCapacity, hmin, hmax, sub_zero]

/-- Three prescribed increments, where chronology lowers required capacity. -/
def spillExampleNet (k : ℕ) : ℝ := if k = 0 then 3 else if k = 1 then -2 else 3

theorem spill_example_drawdown : maxDrawdown spillExampleNet 3 = 2 := by
  norm_num [maxDrawdown, runningHigh, cumEnergy, spillExampleNet, Finset.sum_range_succ]

theorem spill_example_capacity (C : ℝ) :
    (∃ initial spill state, SpillFeasible 3 0 C initial spillExampleNet spill state) ↔ 2 ≤ C := by
  rw [spill_capacity_iff, spill_example_drawdown, zero_add]

/-- Without spill this same schedule requires the full range 4, rather than 2. -/
theorem spill_example_no_spill_capacity :
    requiredCapacity 3 0 spillExampleNet = 4 := by
  have hmin : minPrefix 3 spillExampleNet = 0 := by
    apply le_antisymm
    · simpa using (prefix_mem_interval spillExampleNet (k := 0) (n := 3) (by omega)).1
    · obtain ⟨k, hk, he⟩ := minPrefix_attained 3 spillExampleNet
      rw [← he]
      interval_cases k <;> norm_num [cumEnergy, spillExampleNet, Finset.sum_range_succ]
  have hmax : maxPrefix 3 spillExampleNet = 4 := by
    apply le_antisymm
    · obtain ⟨k, hk, he⟩ := maxPrefix_attained 3 spillExampleNet
      rw [← he]
      interval_cases k <;> norm_num [cumEnergy, spillExampleNet, Finset.sum_range_succ]
    · have h := (prefix_mem_interval spillExampleNet (k := 3) (n := 3) le_rfl).2
      norm_num [cumEnergy, spillExampleNet, Finset.sum_range_succ] at h
      exact h
  rw [requiredCapacity, hmin, hmax]
  norm_num

/-- A fleet planner commits one initial charge across all scenarios. The minimum
startup requirement comes from prefixes, while hardware must cover all drawdowns.
Spill decisions may depend on the scenario. No finiteness assumption is needed. -/
theorem shared_start_iff {S : Type*} (net : S → ℕ → ℝ)
    (n : ℕ) (reserve capacity budget : ℝ) :
    (∃ initial ≤ budget, ∀ s, ∃ spill state,
      SpillFeasible n reserve capacity initial (net s) spill state) ↔
      (∀ s, reserve + maxDrawdown (net s) n ≤ capacity) ∧
      (∀ s, ∀ j ≤ n, reserve ≤ budget + cumEnergy (net s) j) := by
  constructor
  · rintro ⟨initial, hi, plans⟩
    constructor
    · intro s
      exact (spill_capacity_iff n reserve capacity (net s)).mp ⟨initial, plans s⟩
    · intro s j hj
      have h := ((spill_fixed_initial_iff n reserve capacity initial (net s)).mp
        (plans s)).2.1 j hj
      linarith only [hi, h]
  · rintro ⟨hc, hb⟩
    refine ⟨min budget capacity, min_le_left _ _, fun s => ?_⟩
    obtain ⟨initial, plan⟩ := (spill_capacity_iff n reserve capacity (net s)).mpr (hc s)
    obtain ⟨hi, hp, hd⟩ :=
      (spill_fixed_initial_iff n reserve capacity initial (net s)).mp plan
    apply (spill_fixed_initial_iff n reserve capacity _ (net s)).mpr
    refine ⟨min_le_right _ _, ?_, hd⟩
    intro j hj
    rcases le_total budget capacity with h | h
    · rw [min_eq_left h]
      exact hb s j hj
    · rw [min_eq_right h]
      linarith only [hi, hp j hj]

end
end EnergyLib.Storage
