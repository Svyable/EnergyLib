-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# Exact capacity sizing for a prescribed finite ideal storage schedule

A sequence of signed stored-energy increments is prescribed in advance. Positive increments
add energy, negative increments remove energy. The initial state is either fixed or freely
selected. We impose lower reserve and upper capacity at every discrete boundary, including
both endpoints. There is no curtailment, purchase decision, power limit, leakage, or efficiency
loss in this model.

The result is a mathematical sizing certificate, not a physical safety assessment or a
replacement for Englib's per-step storage certificate. Net increments can be supplied by
a separately verified dispatch model.
-/

@[expose] public section

namespace EnergyLib.Storage

open scoped BigOperators

noncomputable section

/-- Signed cumulative stored-energy change before period `k`. -/
def cumEnergy (net : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range k, net i

@[simp] theorem prefix_zero (net : ℕ → ℝ) : cumEnergy net 0 = 0 := by
  simp [cumEnergy]

/-- Every additional period adds exactly its prescribed net energy. -/
theorem prefix_succ (net : ℕ → ℝ) (k : ℕ) :
    cumEnergy net (k + 1) = cumEnergy net k + net k := by
  simp [cumEnergy, Finset.sum_range_succ]

/-- A feasible boundary-state trajectory for `n` prescribed increments. -/
def Feasible (n : ℕ) (reserve capacity initial : ℝ) (net state : ℕ → ℝ) : Prop :=
  state 0 = initial ∧
    (∀ k < n, state (k + 1) = state k + net k) ∧
    (∀ k ≤ n, reserve ≤ state k ∧ state k ≤ capacity)

/-- Energy conservation forces a unique boundary state at every time on the horizon. -/
theorem state_eq_prefix {n : ℕ} {reserve capacity initial : ℝ} {net state : ℕ → ℝ}
    (h : Feasible n reserve capacity initial net state) :
    ∀ k ≤ n, state k = initial + cumEnergy net k := by
  intro k
  induction k with
  | zero => intro _; simpa using h.1
  | succ k ih =>
    intro hk
    rw [h.2.1 k (by omega), ih (by omega), prefix_succ, add_assoc]

/-- The cumEnergy inequalities are necessary and sufficient for actual trajectory feasibility. -/
theorem exists_feasible_iff (n : ℕ) (reserve capacity initial : ℝ) (net : ℕ → ℝ) :
    (∃ state, Feasible n reserve capacity initial net state) ↔
      ∀ k ≤ n, reserve ≤ initial + cumEnergy net k ∧ initial + cumEnergy net k ≤ capacity := by
  constructor
  · rintro ⟨state, h⟩ k hk
    rw [← state_eq_prefix h k hk]
    exact h.2.2 k hk
  · intro h
    refine ⟨fun k => initial + cumEnergy net k, ?_, ?_, h⟩
    · simp
    · intro k _
      change initial + cumEnergy net (k + 1) = initial + cumEnergy net k + net k
      rw [prefix_succ, add_assoc]

/-- The cumulative sums form a finite nonempty set, including the initial zero. -/
def prefixValues (n : ℕ) (net : ℕ → ℝ) : Finset ℝ :=
  (Finset.range (n + 1)).image (cumEnergy net)

theorem prefixValues_nonempty (n : ℕ) (net : ℕ → ℝ) :
    (prefixValues n net).Nonempty := by
  refine ⟨0, ?_⟩
  apply Finset.mem_image.mpr
  exact ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), prefix_zero net⟩

/-- Lowest cumulative net energy over all boundary times. -/
def minPrefix (n : ℕ) (net : ℕ → ℝ) : ℝ :=
  (prefixValues n net).min' (prefixValues_nonempty n net)

/-- Highest cumulative net energy over all boundary times. -/
def maxPrefix (n : ℕ) (net : ℕ → ℝ) : ℝ :=
  (prefixValues n net).max' (prefixValues_nonempty n net)

/-- Every cumulative change is between its attained extrema. -/
theorem prefix_mem_interval {n k : ℕ} (net : ℕ → ℝ) (hk : k ≤ n) :
    minPrefix n net ≤ cumEnergy net k ∧ cumEnergy net k ≤ maxPrefix n net := by
  have h : cumEnergy net k ∈ prefixValues n net :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), rfl⟩
  exact ⟨Finset.min'_le _ _ h, Finset.le_max' _ _ h⟩

/-- The minimum cumulative change occurs at an actual time. -/
theorem minPrefix_attained (n : ℕ) (net : ℕ → ℝ) :
    ∃ k ≤ n, cumEnergy net k = minPrefix n net := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Finset.min'_mem (prefixValues n net)
    (prefixValues_nonempty n net))
  exact ⟨k, by have := Finset.mem_range.mp hk; omega, he⟩

/-- The maximum cumulative change occurs at an actual time. -/
theorem maxPrefix_attained (n : ℕ) (net : ℕ → ℝ) :
    ∃ k ≤ n, cumEnergy net k = maxPrefix n net := by
  obtain ⟨k, hk, he⟩ := Finset.mem_image.mp (Finset.max'_mem (prefixValues n net)
    (prefixValues_nonempty n net))
  exact ⟨k, by have := Finset.mem_range.mp hk; omega, he⟩

/-- A fixed initial state is feasible exactly when the two attained extrema fit. -/
theorem fixed_initial_iff (n : ℕ) (reserve capacity initial : ℝ) (net : ℕ → ℝ) :
    (∃ state, Feasible n reserve capacity initial net state) ↔
      reserve ≤ initial + minPrefix n net ∧ initial + maxPrefix n net ≤ capacity := by
  rw [exists_feasible_iff]
  constructor
  · intro h
    obtain ⟨i, hi, hei⟩ := minPrefix_attained n net
    obtain ⟨j, hj, hej⟩ := maxPrefix_attained n net
    exact ⟨hei ▸ (h i hi).1, hej ▸ (h j hj).2⟩
  · rintro ⟨hl, hu⟩ k hk
    obtain ⟨hmin, hmax⟩ := prefix_mem_interval net hk
    exact ⟨by linarith, by linarith⟩

/-- Minimum total capacity including the specified lower reserve, when initial energy is free. -/
def requiredCapacity (n : ℕ) (reserve : ℝ) (net : ℕ → ℝ) : ℝ :=
  reserve + maxPrefix n net - minPrefix n net

/-- A sharp choice of initial energy attains minimum capacity. -/
def requiredInitial (n : ℕ) (reserve : ℝ) (net : ℕ → ℝ) : ℝ :=
  reserve - minPrefix n net

/-- Exact existence criterion for capacity with freely chosen initial energy. -/
theorem free_initial_iff (n : ℕ) (reserve capacity : ℝ) (net : ℕ → ℝ) :
    (∃ initial state, Feasible n reserve capacity initial net state) ↔
      requiredCapacity n reserve net ≤ capacity := by
  constructor
  · rintro ⟨initial, state, h⟩
    obtain ⟨hl, hu⟩ := (fixed_initial_iff n reserve capacity initial net).mp ⟨state, h⟩
    unfold requiredCapacity
    linarith
  · intro h
    refine ⟨requiredInitial n reserve net, ?_⟩
    apply (fixed_initial_iff n reserve capacity _ net).mpr
    unfold requiredCapacity at h
    unfold requiredInitial
    exact ⟨by linarith, by linarith⟩

/-- At exactly the minimum capacity the sharp initial state is the only feasible one. -/
theorem requiredInitial_unique (n : ℕ) (reserve initial : ℝ) (net : ℕ → ℝ)
    (h : ∃ state, Feasible n reserve (requiredCapacity n reserve net) initial net state) :
    initial = requiredInitial n reserve net := by
  obtain ⟨hl, hu⟩ := (fixed_initial_iff n reserve _ initial net).mp h
  unfold requiredCapacity at hu
  unfold requiredInitial
  linarith

/-- The minimum capacity and initial energy are simultaneously attainable. -/
theorem minimum_capacity_attained (n : ℕ) (reserve : ℝ) (net : ℕ → ℝ) :
    ∃ state, Feasible n reserve (requiredCapacity n reserve net)
      (requiredInitial n reserve net) net state := by
  apply (fixed_initial_iff n reserve _ _ net).mpr
  unfold requiredCapacity requiredInitial
  exact ⟨by linarith, by linarith⟩

/-- Returning to the initial state requires and is guaranteed by zero net total energy. -/
theorem cyclic_iff {n : ℕ} {reserve capacity initial : ℝ} {net state : ℕ → ℝ}
    (h : Feasible n reserve capacity initial net state) :
    state n = state 0 ↔ cumEnergy net n = 0 := by
  rw [state_eq_prefix h n le_rfl, h.1]
  constructor <;> intro he <;> linarith

/-- A concrete three-period schedule. Values are abstract energy units. -/
def exampleNet (k : ℕ) : ℝ :=
  if k = 0 then 2 else if k = 1 then -5 else if k = 2 then 3 else 0

/-- Capacity five with initial energy three is feasible; this uses the actual finite prefixes. -/
theorem example_feasible : ∃ state, Feasible 3 0 5 3 exampleNet state := by
  apply (exists_feasible_iff 3 0 5 3 exampleNet).mpr
  intro k hk
  interval_cases k <;> norm_num [cumEnergy, exampleNet, Finset.sum_range_succ]

/-- Capacity below five cannot serve this schedule, even if initial energy is freely chosen. -/
theorem example_capacity_lower {C : ℝ} (h : ∃ initial state, Feasible 3 0 C initial exampleNet state) :
    5 ≤ C := by
  obtain ⟨initial, state, hs⟩ := h
  have h1 := hs.2.2 1 (by omega)
  have h2 := hs.2.2 2 (by omega)
  rw [state_eq_prefix hs 1 (by omega)] at h1
  rw [state_eq_prefix hs 2 (by omega)] at h2
  have hp1 : cumEnergy exampleNet 1 = 2 := by norm_num [cumEnergy, exampleNet, Finset.sum_range_succ]
  have hp2 : cumEnergy exampleNet 2 = -3 := by norm_num [cumEnergy, exampleNet, Finset.sum_range_succ]
  rw [hp1] at h1
  rw [hp2] at h2
  linarith only [h1.2, h2.1]

end
end EnergyLib.Storage
