-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Tracking a moving band under rate limits

One controlled quantity must stay inside a band that moves each period. It can
rise by at most `up t` and fall by at most `down t`. It may be generator output,
stored energy, or a traded position. A policy sees a fixed number of future
periods. This file holds the native definitions.
-/

@[expose] public section
namespace EnergyLib.Dispatch.Foresight

/-- Required band and rate limits for every period. -/
structure Task where
  lo : ℕ → ℝ
  hi : ℕ → ℝ
  up : ℕ → ℝ
  down : ℕ → ℝ

/-- A path obeys both rate limits. -/
def Follows (T : Task) (x : ℕ → ℝ) : Prop :=
  ∀ t, x (t + 1) ≤ x t + T.up t ∧ x t ≤ x (t + 1) + T.down t

/-- A path misses the band by at most `e` in every period. -/
def Within (e : ℝ) (T : Task) (x : ℕ → ℝ) : Prop :=
  ∀ t, T.lo t - e ≤ x t ∧ x t ≤ T.hi t + e

/-- Perfect foresight can keep the path inside the band forever. -/
def Solvable (T : Task) : Prop := ∃ x, Follows T x ∧ Within 0 T x

/-- Bands lie in `[0, G]`. The path can always rise by `p` and fall by `q`. -/
structure InClass (G p q : ℝ) (T : Task) : Prop where
  lo_nonneg : ∀ t, 0 ≤ T.lo t
  hi_le : ∀ t, T.hi t ≤ G
  le_up : ∀ t, p ≤ T.up t
  le_down : ∀ t, q ≤ T.down t

/-- At time `t` both tasks show the same bands through `t + H` and the same
rate limits up to that period. -/
def SameView (H t : ℕ) (T S : Task) : Prop :=
  (∀ s ≤ t + H, T.lo s = S.lo s ∧ T.hi s = S.hi s) ∧
    ∀ s < t + H, T.up s = S.up s ∧ T.down s = S.down s

abbrev Policy := Task → ℕ → ℝ

/-- A policy uses only the past and the next `H` periods. -/
def Policy.Foresees (π : Policy) (H : ℕ) : Prop :=
  ∀ T S t, SameView H t T S → π T t = π S t

/-- The policy obeys the limits, stays in `[0, G]`, and misses by at most `e`
on every task that perfect foresight could solve. -/
def Policy.Guarantees (π : Policy) (G p q e : ℝ) : Prop :=
  ∀ T, InClass G p q T → Solvable T →
    Follows T (π T) ∧ Within e T (π T) ∧ ∀ t, 0 ≤ π T t ∧ π T t ≤ G

/-- Total change allowed over `k` periods from `t`. -/
def total (r : ℕ → ℝ) (t k : ℕ) : ℝ := ∑ i ∈ Finset.range k, r (t + i)

theorem total_zero (r : ℕ → ℝ) (t : ℕ) : total r t 0 = 0 := by simp [total]

theorem total_succ (r : ℕ → ℝ) (t k : ℕ) : total r t (k + 1) = total r t k + r (t + k) := by
  simp [total, Finset.sum_range_succ]

theorem total_succ' (r : ℕ → ℝ) (t k : ℕ) : total r t (k + 1) = r t + total r (t + 1) k := by
  rw [total, Finset.sum_range_succ', add_comm, add_zero, total]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [add_right_comm, add_assoc]

theorem total_add (r : ℕ → ℝ) (t j k : ℕ) :
    total r t (j + k) = total r t j + total r (t + j) k := by
  simp [total, Finset.sum_range_add, add_assoc]

theorem mul_le_total {r : ℕ → ℝ} {c : ℝ} (h : ∀ t, c ≤ r t) (t k : ℕ) : k * c ≤ total r t k := by
  have := Finset.card_nsmul_le_sum (Finset.range k) (fun i => r (t + i)) c fun i _ => h _
  simpa [total] using this

theorem Follows.rise {T : Task} {x : ℕ → ℝ} (h : Follows T x) (t k : ℕ) :
    x (t + k) ≤ x t + total T.up t k := by
  induction k with
  | zero => simp [total_zero]
  | succ k ih =>
    rw [total_succ]
    have := (h (t + k)).1
    rw [← add_assoc]
    linarith

theorem Follows.fall {T : Task} {x : ℕ → ℝ} (h : Follows T x) (t k : ℕ) :
    x t ≤ x (t + k) + total T.down t k := by
  induction k with
  | zero => simp [total_zero]
  | succ k ih =>
    rw [total_succ]
    have := (h (t + k)).2
    rw [← add_assoc, ← add_assoc]
    linarith

end EnergyLib.Dispatch.Foresight
