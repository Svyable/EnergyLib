-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.SliceBound
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Exact shared-object capacity on a tree

Use the existing SliceBound cut-covering model, not a new routing
or electrical-flow carrier. A tree edge's deletion defines its fundamental
cut; the demand on that cut is precisely the minimum feasible capacity of
that edge. All such capacities simultaneously suffice, because a simple
path between two separated terminals has a crossing edge that separates
those terminals in its fundamental cut. Nonnegative weighted cost is
therefore minimized exactly by this capacity vector. This is the classical
unique-path property of trees applied to shared objects, not a novelty claim.
-/

@[expose] public section

open scoped BigOperators
open Finset SimpleGraph

namespace EnergyLib.SliceBound

noncomputable section
variable {V E I : Type*} [Fintype E] [Fintype I]
variable (G : SimpleGraph V) (src dst : E → V)

/-- The side of the fundamental cut containing the indexed edge's source. -/
def fundamentalCut (e : E) : Set V :=
  {v | (G.deleteEdges {s(src e, dst e)}).Reachable (src e) v}

/-- Exact per-edge demand on the tree. -/
def treeCapacity (S : I → Finset V) (b : I → ℝ) (e : E) : ℝ :=
  cutDemand S b (fundamentalCut G src dst e)

/-- An adjacency of the edge-indexed graph is represented once, up to orientation.
The indexing itself is kept separate from the native tree predicate. -/
def CoversEdges : Prop :=
  ∀ u v, G.Adj u v → ∃ e,
    (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)

private theorem bridge_of_adj (hG : G.IsTree) {u v : V} (h : G.Adj u v) :
    G.IsBridge s(u, v) :=
  (SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp hG.isAcyclic) h

omit [Fintype E] in
/-- A fundamental cut crosses exactly the corresponding tree edge. -/
theorem fundamental_crosses_iff (hG : G.IsTree) (hadj : ∀ e, G.Adj (src e) (dst e))
    (hinj : Function.Injective (fun e => s(src e, dst e))) (e f : E) :
    Crosses src dst (fundamentalCut G src dst e) f ↔ f = e := by
  classical
  by_cases hef : f = e
  · subst f
    have hno : ¬ (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (dst e) :=
      SimpleGraph.isBridge_iff.mp (bridge_of_adj G hG (hadj e))
    have hyes : (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (src e) :=
      SimpleGraph.Reachable.refl _
    constructor
    · intro _
      rfl
    · intro _
      exact iff_of_true hyes hno
  · have hne : s(src f, dst f) ≠ s(src e, dst e) := fun he => hef (hinj he)
    have hremain : (G.deleteEdges {s(src e, dst e)}).Adj (src f) (dst f) :=
      SimpleGraph.deleteEdges_adj.mpr ⟨hadj f, by simpa using hne⟩
    have hsame : (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (src f) ↔
        (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (dst f) :=
      ⟨fun h => h.trans hremain.reachable, fun h => h.trans hremain.symm.reachable⟩
    constructor
    · intro hc
      change (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (src f) ↔
        ¬ (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (dst f) at hc
      exact False.elim (by tauto)
    · intro h
      exact (hef h).elim

/-- Only one edge contributes to the fundamental cut's capacity. -/
theorem fundamental_cutCapacity (hG : G.IsTree)
    (hadj : ∀ e, G.Adj (src e) (dst e))
    (hinj : Function.Injective (fun e => s(src e, dst e)))
    (c : E → ℝ) (e : E) :
    cutCapacity src dst c (fundamentalCut G src dst e) = c e := by
  classical
  simp only [cutCapacity, fundamental_crosses_iff G src dst hG hadj hinj]
  rw [Finset.sum_ite_eq', ite_eq_left (mem_univ e)]

omit [Fintype E] in
private theorem walk_crosses (hcover : CoversEdges G src dst)
    {u v : V} (p : G.Walk u v) (A : Set V) (ha : u ∈ A) (hb : v ∉ A) :
    ∃ e, s(src e, dst e) ∈ p.edges ∧ Crosses src dst A e := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons u w v hadj p ih =>
    by_cases hw : w ∈ A
    · obtain ⟨e, he, hc⟩ := ih hw hb
      exact ⟨e, by simp [he], hc⟩
    · obtain ⟨e, he | he⟩ := hcover u w hadj
      · refine ⟨e, ?_, ?_⟩
        · simp [he.1, he.2]
        · simp [Crosses, he.1, he.2, ha, hw]
      · refine ⟨e, ?_, ?_⟩
        · simp [he.1, he.2, Sym2.eq_swap]
        · simp [Crosses, he.1, he.2, ha, hw]

omit [Fintype E] in
/-- A tree path containing an edge has endpoints on opposite sides of the
fundamental cut. This uses the native no-crossing-twice lemma for trails. -/
private theorem path_splits_fundamental (hG : G.IsTree)
    (hadj : ∀ e, G.Adj (src e) (dst e)) {u v : V} (p : G.Walk u v)
    (hp : p.IsPath) (e : E) (he : s(src e, dst e) ∈ p.edges) :
    (u ∈ fundamentalCut G src dst e ∧ v ∉ fundamentalCut G src dst e) ∨
    (v ∈ fundamentalCut G src dst e ∧ u ∉ fundamentalCut G src dst e) := by
  classical
  have hno : ¬ (G.deleteEdges {s(src e, dst e)}).Reachable (src e) (dst e) :=
    SimpleGraph.isBridge_iff.mp (bridge_of_adj G hG (hadj e))
  by_cases hu : u ∈ fundamentalCut G src dst e
  · by_cases hv : v ∈ fundamentalCut G src dst e
    · have huR : (G.deleteEdges {s(src e, dst e)}).Reachable (src e) u := hu
      have hvR : (G.deleteEdges {s(src e, dst e)}).Reachable (src e) v := hv
      have hu' : ¬ (G.deleteEdges {s(src e, dst e)}).Reachable u (dst e) :=
        fun h => hno (huR.trans h)
      have hv' : ¬ (G.deleteEdges {s(src e, dst e)}).Reachable v (dst e) :=
        fun h => hno (hvR.trans h)
      exact (hp.isTrail.notMem_edges_of_not_reachable hu' hv' he).elim
    · exact Or.inl ⟨hu, hv⟩
  · by_cases hv : v ∈ fundamentalCut G src dst e
    · exact Or.inr ⟨hv, hu⟩
    · have hswap : s(dst e, src e) = s(src e, dst e) := Sym2.eq_swap
      have hu' : ¬ (G.deleteEdges {s(dst e, src e)}).Reachable u (src e) := by
        rw [hswap]
        exact fun h => hu h.symm
      have hv' : ¬ (G.deleteEdges {s(dst e, src e)}).Reachable v (src e) := by
        rw [hswap]
        exact fun h => hv h.symm
      have he' : s(dst e, src e) ∈ p.edges := hswap.symm ▸ he
      exact (hp.isTrail.notMem_edges_of_not_reachable hu' hv' he').elim

omit [Fintype E] in
/-- Each object split by an arbitrary cut has an actual crossing tree edge
whose fundamental cut splits that same object. -/
theorem split_has_fundamental_crossing (hG : G.IsTree)
    (hadj : ∀ e, G.Adj (src e) (dst e)) (hcover : CoversEdges G src dst)
    (S : Finset V) (A : Set V) (hs : Splits S A) :
    ∃ e, Crosses src dst A e ∧ Splits S (fundamentalCut G src dst e) := by
  obtain ⟨⟨u, hu, huA⟩, v, hv, hvA⟩ := hs
  obtain ⟨p, hp⟩ := (hG.connected u v).exists_isPath
  obtain ⟨e, he, hc⟩ := walk_crosses G src dst hcover p A huA hvA
  refine ⟨e, hc, ?_⟩
  rcases path_splits_fundamental G src dst hG hadj p hp e he with h | h
  · exact ⟨⟨u, hu, h.1⟩, v, hv, h.2⟩
  · exact ⟨⟨v, hv, h.1⟩, u, hu, h.2⟩

omit [Fintype E] in
theorem treeCapacity_nonneg (S : I → Finset V) (b : I → ℝ)
    (hb : ∀ i, 0 ≤ b i) (e : E) : 0 ≤ treeCapacity G src dst S b e := by
  classical
  unfold treeCapacity cutDemand
  apply Finset.sum_nonneg
  intro i _
  split_ifs
  · exact hb i
  · exact le_rfl

/-- The fundamental demands simultaneously satisfy ALL cuts. -/
theorem treeCapacity_feasible (hG : G.IsTree)
    (hadj : ∀ e, G.Adj (src e) (dst e)) (hcover : CoversEdges G src dst)
    (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    CutFeasible src dst (treeCapacity G src dst S b) S b := by
  classical
  intro A
  unfold cutDemand
  calc
    ∑ i, (if Splits (S i) A then b i else 0) ≤
        ∑ i, ∑ e, (if Crosses src dst A e then
          (if Splits (S i) (fundamentalCut G src dst e) then b i else 0) else 0) := by
      apply Finset.sum_le_sum
      intro i _
      have hnon : ∀ e, 0 ≤ (if Crosses src dst A e then
          (if Splits (S i) (fundamentalCut G src dst e) then b i else 0) else 0) := by
        intro e
        split_ifs <;> first | exact hb i | exact le_rfl
      by_cases hs : Splits (S i) A
      · obtain ⟨e, hc, hf⟩ := split_has_fundamental_crossing G src dst hG hadj hcover
          (S i) A hs
        rw [ite_eq_left hs]
        have h := Finset.single_le_sum (fun e _ => hnon e) (mem_univ e)
        simpa only [ite_eq_left hc, ite_eq_left hf] using h
      · rw [ite_eq_right hs]
        exact Finset.sum_nonneg fun e _ => hnon e
    _ = cutCapacity src dst (treeCapacity G src dst S b) A := by
      rw [Finset.sum_comm]
      unfold cutCapacity treeCapacity cutDemand
      apply Finset.sum_congr rfl
      intro e _
      by_cases he : Crosses src dst A e
      · simp [he]
      · simp [he]

/-- Componentwise least feasible capacities, for an edge indexing with no duplicates. -/
theorem tree_feasible_iff (hG : G.IsTree) (hadj : ∀ e, G.Adj (src e) (dst e))
    (hcover : CoversEdges G src dst)
    (hinj : Function.Injective (fun e => s(src e, dst e)))
    (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (c : E → ℝ) :
    CutFeasible src dst c S b ↔ ∀ e, treeCapacity G src dst S b e ≤ c e := by
  classical
  constructor
  · intro h e
    have hcut := h (fundamentalCut G src dst e)
    rw [fundamental_cutCapacity G src dst hG hadj hinj] at hcut
    exact hcut
  · intro h A
    refine (treeCapacity_feasible G src dst hG hadj hcover S b hb A).trans ?_
    unfold cutCapacity
    apply Finset.sum_le_sum
    intro e _
    split_ifs
    · exact h e
    · exact le_rfl

/-- Exact cost optimum and an attaining capacity vector. -/
theorem tree_isLeast_cost (hG : G.IsTree) (hadj : ∀ e, G.Adj (src e) (dst e))
    (hcover : CoversEdges G src dst)
    (hinj : Function.Injective (fun e => s(src e, dst e)))
    (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i)
    (w : E → ℝ) (hw : ∀ e, 0 ≤ w e) :
    IsLeast {z : ℝ | ∃ c : E → ℝ, (∀ e, 0 ≤ c e) ∧
      CutFeasible src dst c S b ∧ z = ∑ e, w e * c e}
      (∑ e, w e * treeCapacity G src dst S b e) := by
  refine ⟨⟨treeCapacity G src dst S b, treeCapacity_nonneg G src dst S b hb,
    treeCapacity_feasible G src dst hG hadj hcover S b hb, rfl⟩, ?_⟩
  rintro z ⟨c, _, hf, rfl⟩
  have h := (tree_feasible_iff G src dst hG hadj hcover hinj S b hb c).mp hf
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (hw e)

end
end EnergyLib.SliceBound
