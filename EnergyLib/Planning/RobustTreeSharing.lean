-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.TreeExact
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max

/-!
# Robust shared-tree capacity

Direct consumer of the native RootedTree capacity theorem in TreeExact.
A static all-scenario design needs the maximum cut demand on each edge;
no single scenario need attain all these maxima. With a cardinal budget
of extra objects, an edge's maximum may be attained by a subset consisting
only of objects split by that edge's cut.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace EnergyLib.SliceBound

noncomputable section

namespace RootedTree

variable {V I K : Type*} [Fintype I] (T : RootedTree V)

/-- Maximum demand below one edge over a nonempty finite scenario family. -/
def robustTreeCapacity (D : Finset K) (hD : D.Nonempty)
    (S : K → I → Finset V) (b : K → I → ℝ) (e : T.Edge) : ℝ :=
  D.sup' hD (fun k => cutDemand (S k) (b k) (T.below e.1))

theorem below_demand_le_robust (D : Finset K) (hD : D.Nonempty)
    (S : K → I → Finset V) (b : K → I → ℝ) (e : T.Edge) {k : K} (hk : k ∈ D) :
    cutDemand (S k) (b k) (T.below e.1) ≤ T.robustTreeCapacity D hD S b e :=
  Finset.le_sup' (fun k => cutDemand (S k) (b k) (T.below e.1)) hk

theorem robustTreeCapacity_nonneg (D : Finset K) (hD : D.Nonempty)
    (S : K → I → Finset V) (b : K → I → ℝ)
    (hb : ∀ k ∈ D, ∀ i, 0 ≤ b k i) (e : T.Edge) :
    0 ≤ T.robustTreeCapacity D hD S b e := by
  classical
  obtain ⟨k, hk⟩ := hD
  have hnon : 0 ≤ cutDemand (S k) (b k) (T.below e.1) := by
    unfold cutDemand
    apply Finset.sum_nonneg
    intro i _
    split_ifs
    · exact hb k hk i
    · exact le_rfl
  exact hnon.trans (T.below_demand_le_robust D ⟨k, hk⟩ S b e hk)

variable [Fintype V] [DecidableEq V]

/-- Exact all-scenario feasibility in the native TreeExact edge carrier. -/
theorem robust_tree_feasible_iff (D : Finset K) (hD : D.Nonempty)
    (S : K → I → Finset V) (b : K → I → ℝ)
    (hb : ∀ k ∈ D, ∀ i, 0 ≤ b k i) (c : T.Edge → ℝ) :
    (∀ k ∈ D, CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1)
      c (S k) (b k)) ↔
      ∀ e, T.robustTreeCapacity D hD S b e ≤ c e := by
  classical
  constructor
  · intro h e
    unfold robustTreeCapacity
    apply Finset.sup'_le
    intro k hk
    exact T.cutDemand_below_le (S k) (b k) (h k hk) e
  · intro h k hk A
    refine (T.below_feasible (S k) (b k) (hb k hk) A).trans ?_
    unfold cutCapacity
    apply Finset.sum_le_sum
    intro e _
    split_ifs
    · exact (T.below_demand_le_robust D hD S b e hk).trans (h e)
    · exact le_rfl

/-- The weighted robust cost is attained by the per-edge maxima. -/
theorem robust_tree_isLeast_cost (D : Finset K) (hD : D.Nonempty)
    (S : K → I → Finset V) (b : K → I → ℝ)
    (hb : ∀ k ∈ D, ∀ i, 0 ≤ b k i) (w : T.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) :
    IsLeast {z : ℝ | ∃ c : T.Edge → ℝ, (∀ e, 0 ≤ c e) ∧
      (∀ k ∈ D, CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1)
        c (S k) (b k)) ∧ z = ∑ e, w e * c e}
      (∑ e, w e * T.robustTreeCapacity D hD S b e) := by
  have h := T.robust_tree_feasible_iff D hD S b hb
  refine ⟨⟨T.robustTreeCapacity D hD S b, T.robustTreeCapacity_nonneg D hD S b hb,
    (h _).mpr (fun _ => le_rfl), rfl⟩, ?_⟩
  rintro z ⟨c, _, hc, rfl⟩
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ((h c).mp hc e) (hw e)

end RootedTree

variable {V I : Type*} [Fintype I]

/-- All shock subsets with at most k objects. -/
def shockSets (k : ℕ) : Finset (Finset I) := by
  classical
  exact univ.powerset.filter (fun T => T.card ≤ k)

theorem mem_shockSets (k : ℕ) (T : Finset I) :
    T ∈ shockSets k ↔ T.card ≤ k := by
  classical
  simp [shockSets]

theorem shockSets_nonempty (k : ℕ) : (shockSets (I := I) k).Nonempty :=
  ⟨∅, (mem_shockSets k ∅).mpr (by simp)⟩

/-- Baseline plus additional, per-object demand in a shock subset. -/
def shockBill (b d : I → ℝ) (T : Finset I) (i : I) : ℝ := by
  classical
  exact b i + if i ∈ T then d i else 0

omit [Fintype I] in
theorem shockBill_nonneg (b d : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (T : Finset I) : ∀ i, 0 ≤ shockBill b d T i := by
  classical
  intro i
  unfold shockBill
  split_ifs
  · exact add_nonneg (hb i) (hd i)
  · simpa using hb i

/-- Deleting shocks that do not split this cut preserves its demand exactly. -/
theorem cutDemand_shock_filter (S : I → Finset V) (b d : I → ℝ)
    (A : Set V) (T : Finset I) :
    cutDemand S (shockBill b d (by
      classical
      exact T.filter (fun i => Splits (S i) A))) A =
      cutDemand S (shockBill b d T) A := by
  classical
  unfold cutDemand
  apply Finset.sum_congr rfl
  intro i _
  by_cases hs : Splits (S i) A
  · simp [hs, shockBill]
  · simp [hs]

/-- An optimal shock subset for this cut uses only split objects. -/
theorem exists_split_shock_maximizer (S : I → Finset V) (b d : I → ℝ)
    (A : Set V) (k : ℕ) :
    ∃ T : Finset I, T.card ≤ k ∧ (∀ i ∈ T, Splits (S i) A) ∧
      ∀ U : Finset I, U.card ≤ k →
        cutDemand S (shockBill b d U) A ≤ cutDemand S (shockBill b d T) A := by
  classical
  obtain ⟨T, hT, hmax⟩ := Finset.exists_mem_eq_sup' (shockSets_nonempty (I := I) k)
    (fun T => cutDemand S (shockBill b d T) A)
  let R := T.filter (fun i => Splits (S i) A)
  refine ⟨R, (Finset.card_le_card (Finset.filter_subset _ _)).trans
    ((mem_shockSets k T).mp hT), ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro U hU
    have hle := Finset.le_sup' (fun T => cutDemand S (shockBill b d T) A)
      ((mem_shockSets k U).mpr hU)
    rw [hmax] at hle
    exact hle.trans_eq (cutDemand_shock_filter S b d A T).symm


namespace RootedTree

variable (T : RootedTree V)

/-- Every edge maximum for cardinal-budget shocks is attained by a subset
of objects split by the native below cut. -/
theorem exists_tree_shock_maximizer (S : I → Finset V) (b d : I → ℝ)
    (k : ℕ) (e : T.Edge) :
    ∃ U : Finset I, U.card ≤ k ∧ (∀ i ∈ U, Splits (S i) (T.below e.1)) ∧
      cutDemand S (shockBill b d U) (T.below e.1) =
        T.robustTreeCapacity (shockSets k) (shockSets_nonempty k)
          (fun _ => S) (shockBill b d) e := by
  obtain ⟨U, hU, hs, hopt⟩ := exists_split_shock_maximizer S b d (T.below e.1) k
  refine ⟨U, hU, hs, le_antisymm ?_ ?_⟩
  · exact T.below_demand_le_robust (shockSets k) (shockSets_nonempty k)
      (fun _ => S) (shockBill b d) e ((mem_shockSets k U).mpr hU)
  · unfold robustTreeCapacity
    apply Finset.sup'_le
    intro W hW
    exact hopt W ((mem_shockSets k W).mp hW)

variable [Fintype V] [DecidableEq V]

/-- Direct robust consumer for at most k shocked objects with nonnegative increments. -/
theorem budget_tree_feasible_iff (S : I → Finset V) (b d : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hd : ∀ i, 0 ≤ d i) (k : ℕ) (c : T.Edge → ℝ) :
    (∀ U : Finset I, U.card ≤ k →
      CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1) c S (shockBill b d U)) ↔
      ∀ e, T.robustTreeCapacity (shockSets k) (shockSets_nonempty k)
        (fun _ => S) (shockBill b d) e ≤ c e := by
  have h := T.robust_tree_feasible_iff (shockSets k) (shockSets_nonempty k)
    (fun _ => S) (shockBill b d) (fun U _ => shockBill_nonneg b d hb hd U) c
  simpa only [mem_shockSets] using h

end RootedTree

end
end EnergyLib.SliceBound
