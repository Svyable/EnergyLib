-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.SharingGap

/-!
# Trees are exact; combining whole-unit networks fails from three sites

**Trees.** A network is a rooted tree, given by a parent for each site other than the root; the
edge of a site `v` joins `v` to its parent. Removing that edge leaves the sites below `v` on one
side, and no other edge crosses that cut.

* `cutDemand_below_le`: every feasible capacity puts at least the demand of the sites below `v` on
  the edge of `v`.
* `below_feasible`: that demand on every edge is feasible. If an object has sites on both sides of
  a cut, walking from one to the other through the tree crosses the cut on an edge whose sites
  below hold one of the two and not the other.
* `isLeast_below`: so this capacity is the least feasible one, edge by edge, and
  `isLeast_tree_cost` gives the cheapest cost for any nonnegative edge prices.
  `tree_cost_eq` rewrites it as `∑ i, b i * (price of the edges that separate S i)`, the edges of
  the smallest subtree joining the sites of `S i`.

**Realization.** Cut feasibility does not mean the capacity is a mix of networks that each
connect all the sites.

* `realizes_two`: on two sites every feasible nonnegative capacity is such a mix.
* `not_realizes_cycle`: on the complete network with `n ≥ 3` sites, half a unit around a cycle is
  feasible but is no mix of whole-unit networks, since each of those uses at least `n - 1` units
  and the cycle has only `n / 2`. So the triangle is the smallest complete network where the cut
  conditions do not give a realization.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace EnergyLib.SliceBound

noncomputable section

/-- A rooted tree: each site except the root has a parent one level up. -/
structure RootedTree (V : Type*) where
  root : V
  parent : V → V
  depth : V → ℕ
  parent_root : parent root = root
  depth_parent : ∀ v, v ≠ root → depth (parent v) + 1 = depth v

namespace RootedTree

variable {V : Type*} (T : RootedTree V)

/-- The sites below `v`, `v` included. -/
def below (v : V) : Set V := {w | ∃ k, T.parent^[k] w = v}

theorem mem_below_self (v : V) : v ∈ T.below v := ⟨0, rfl⟩

theorem mem_below_of_parent {v w : V} (h : T.parent w ∈ T.below v) : w ∈ T.below v := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, (Function.iterate_succ_apply T.parent k w).trans hk⟩

theorem parent_mem_below {v e : V} (h : v ∈ T.below e) (hne : v ≠ e) : T.parent v ∈ T.below e := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk hne
  | succ k => exact ⟨k, (Function.iterate_succ_apply T.parent k v).symm.trans hk⟩

theorem depth_parent_le (u : V) : T.depth (T.parent u) ≤ T.depth u := by
  by_cases hu : u = T.root
  · rw [hu, T.parent_root]
  · have := T.depth_parent u hu
    omega

theorem depth_iterate_le (k : ℕ) (u : V) : T.depth (T.parent^[k] u) ≤ T.depth u := by
  induction k generalizing u with
  | zero => exact le_rfl
  | succ k ih =>
    show T.depth (T.parent^[k] (T.parent u)) ≤ T.depth u
    exact (ih _).trans (T.depth_parent_le u)

/-- A site strictly below `v` is deeper than `v`. -/
theorem depth_lt_of_mem_below {v w : V} (h : w ∈ T.below v) (hne : w ≠ v) :
    T.depth v < T.depth w := by
  obtain ⟨k, hk⟩ := h
  cases k with
  | zero => exact absurd hk hne
  | succ k =>
    have hw : w ≠ T.root := by
      rintro rfl
      apply hne
      rw [← hk]
      exact (Function.iterate_fixed T.parent_root _).symm
    have hk' : T.parent^[k] (T.parent w) = v := hk
    have h1 := T.depth_parent w hw
    have h2 := T.depth_iterate_le k (T.parent w)
    rw [hk'] at h2
    omega

theorem eq_root_of_depth_eq_zero {v : V} (h : T.depth v = 0) : v = T.root := by
  by_contra hv
  have := T.depth_parent v hv
  omega

/-- Every site is below the root. -/
theorem mem_below_root (v : V) : v ∈ T.below T.root := by
  induction h : T.depth v using Nat.strong_induction_on generalizing v with
  | _ m ih =>
    by_cases hv : v = T.root
    · rw [hv]
      exact T.mem_below_self _
    · have h1 := T.depth_parent v hv
      exact T.mem_below_of_parent (ih (T.depth (T.parent v)) (by omega) (T.parent v) rfl)

theorem parent_not_mem_below {e : V} (he : e ≠ T.root) : T.parent e ∉ T.below e := by
  intro h
  have h1 := T.depth_parent e he
  have hne : T.parent e ≠ e := fun h' => by rw [h'] at h1; omega
  have := T.depth_lt_of_mem_below h hne
  omega

/-- The edges of the tree: one for each site other than the root. -/
abbrev Edge := {v // v ≠ T.root}

/-- The cut below an edge is crossed by that edge and no other. -/
theorem crosses_below_iff (e v : T.Edge) :
    Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) (T.below e.1) v ↔ v = e := by
  unfold Crosses
  constructor
  · intro h
    by_contra hne
    have hne' : v.1 ≠ e.1 := fun h' => hne (Subtype.ext h')
    by_cases hv : v.1 ∈ T.below e.1
    · exact (h.mp hv) (T.parent_mem_below hv hne')
    · exact hv (T.mem_below_of_parent (not_not.mp (mt h.mpr hv)))
  · rintro rfl
    exact iff_of_true (T.mem_below_self _) (T.parent_not_mem_below v.2)

theorem cutCapacity_below [Fintype V] [DecidableEq V] (c : T.Edge → ℝ) (e : T.Edge) :
    cutCapacity (fun v : T.Edge => v.1) (fun v => T.parent v.1) c (T.below e.1) = c e := by
  unfold cutCapacity
  rw [Finset.sum_eq_single e]
  · exact ite_eq_left ((T.crosses_below_iff e e).mpr rfl)
  · intro v _ hv
    exact ite_eq_right (mt (T.crosses_below_iff e v).mp hv)
  · intro h
    exact absurd (mem_univ e) h

/-- **Lower bound.** Every feasible capacity carries the demand below each edge on that edge. -/
theorem cutDemand_below_le [Fintype V] [DecidableEq V] {I : Type*} [Fintype I]
    (S : I → Finset V) (b : I → ℝ) {c : T.Edge → ℝ}
    (h : CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1) c S b) (e : T.Edge) :
    cutDemand S b (T.below e.1) ≤ c e := by
  have := h (T.below e.1)
  rwa [T.cutCapacity_below] at this

/-- Walking between two sites on opposite sides of a cut crosses it on an edge whose sites below
hold exactly one of the two. -/
theorem exists_crossing (A : Set V) {a b : V} (ha : a ∈ A) (hb : b ∉ A) :
    ∃ e : T.Edge, Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e ∧
      (a ∈ T.below e.1 ↔ b ∉ T.below e.1) := by
  have key : ∀ m : ℕ, ∀ (A : Set V) (a b : V), T.depth a + T.depth b = m → a ∈ A → b ∉ A →
      ∃ e : T.Edge, Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e ∧
        (a ∈ T.below e.1 ↔ b ∉ T.below e.1) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have step : ∀ (A : Set V) (a b : V), T.depth a + T.depth b = m → T.depth b ≤ T.depth a →
          a ∈ A → b ∉ A → ∃ e : T.Edge, Crosses (fun v : T.Edge => v.1)
            (fun v => T.parent v.1) A e ∧ (a ∈ T.below e.1 ↔ b ∉ T.below e.1) := by
        intro A a b hm hle ha hb
        have hab : a ≠ b := fun h => hb (h ▸ ha)
        have hbelow : b ∉ T.below a := fun h => by
          have := T.depth_lt_of_mem_below h (Ne.symm hab)
          omega
        have har : a ≠ T.root := fun h => hbelow (by rw [h]; exact T.mem_below_root b)
        by_cases hpa : T.parent a ∈ A
        · have hlt : T.depth (T.parent a) + T.depth b < m := by
            have := T.depth_parent a har
            omega
          obtain ⟨e, hcross, hiff⟩ := ih _ hlt A (T.parent a) b rfl hpa hb
          refine ⟨e, hcross, ?_⟩
          by_cases hp : T.parent a ∈ T.below e.1
          · exact iff_of_true (T.mem_below_of_parent hp) (hiff.mp hp)
          · have hbe : b ∈ T.below e.1 := not_not.mp (mt hiff.mpr hp)
            refine iff_of_false ?_ (not_not.mpr hbe)
            intro hae
            by_cases hea : a = e.1
            · exact hbelow (by rw [hea]; exact hbe)
            · exact hp (T.parent_mem_below hae hea)
        · exact ⟨⟨a, har⟩, iff_of_true ha hpa, iff_of_true (T.mem_below_self a) hbelow⟩
      intro A a b hm ha hb
      rcases le_total (T.depth b) (T.depth a) with hle | hle
      · exact step A a b hm hle ha hb
      · obtain ⟨e, hcross, hiff⟩ := step Aᶜ b a (by omega) hle hb (not_not.mpr ha)
        refine ⟨e, ?_, by tauto⟩
        have hc : (e.1 ∈ Aᶜ ↔ T.parent e.1 ∉ Aᶜ) := hcross
        rw [Set.mem_compl_iff, Set.mem_compl_iff] at hc
        show (e.1 ∈ A ↔ T.parent e.1 ∉ A)
        tauto
  exact key _ A a b rfl ha hb

open Classical in
/-- **The demand below each edge is feasible.** -/
theorem below_feasible [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] (S : I → Finset V)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1)
      (fun e => cutDemand S b (T.below e.1)) S b := by
  intro A
  show ∑ i, (if Splits (S i) A then b i else 0) ≤ ∑ e : T.Edge,
    (if Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e then
      cutDemand S b (T.below e.1) else 0)
  have hterm : ∀ i (e : T.Edge), 0 ≤ (if Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1)
      A e then (if Splits (S i) (T.below e.1) then b i else 0) else 0) := fun i e => by
    split_ifs
    · exact hb i
    · exact le_rfl
    · exact le_rfl
  calc ∑ i, (if Splits (S i) A then b i else 0)
      ≤ ∑ i, ∑ e : T.Edge, (if Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e then
          (if Splits (S i) (T.below e.1) then b i else 0) else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hs
        · obtain ⟨⟨x, hx, hxA⟩, y, hy, hyA⟩ := hs
          obtain ⟨e, hcross, hiff⟩ := T.exists_crossing A hxA hyA
          have hsplit : Splits (S i) (T.below e.1) := by
            by_cases hxe : x ∈ T.below e.1
            · exact ⟨⟨x, hx, hxe⟩, y, hy, hiff.mp hxe⟩
            · exact ⟨⟨y, hy, not_not.mp (mt hiff.mpr hxe)⟩, x, hx, hxe⟩
          calc b i = (if Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e then
                (if Splits (S i) (T.below e.1) then b i else 0) else 0) := by
                rw [ite_eq_left hcross, ite_eq_left hsplit]
            _ ≤ _ := Finset.single_le_sum (fun e _ => hterm i e) (mem_univ e)
        · exact Finset.sum_nonneg fun e _ => hterm i e
    _ = ∑ e : T.Edge, (if Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e then
          cutDemand S b (T.below e.1) else 0) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hc : Crosses (fun v : T.Edge => v.1) (fun v => T.parent v.1) A e
        · simp only [hc, ite_true, cutDemand]
        · simp only [hc, ite_false, Finset.sum_const_zero]

/-- **Trees are exact.** The demand below each edge is the least feasible capacity, edge by
edge. -/
theorem isLeast_below [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] (S : I → Finset V)
    (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) :
    IsLeast {c : T.Edge → ℝ | CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1) c S b}
      (fun e => cutDemand S b (T.below e.1)) :=
  ⟨T.below_feasible S b hb, fun _ hc e => T.cutDemand_below_le S b hc e⟩

/-- **Cheapest cost on a tree** for nonnegative edge prices `w`. -/
theorem isLeast_tree_cost [Fintype V] [DecidableEq V] {I : Type*} [Fintype I]
    (S : I → Finset V) (b : I → ℝ) (hb : ∀ i, 0 ≤ b i) (w : T.Edge → ℝ) (hw : ∀ e, 0 ≤ w e) :
    IsLeast {s : ℝ | ∃ c : T.Edge → ℝ,
      CutFeasible (fun v : T.Edge => v.1) (fun v => T.parent v.1) c S b ∧ s = ∑ e, w e * c e}
      (∑ e, w e * cutDemand S b (T.below e.1)) := by
  refine ⟨⟨_, T.below_feasible S b hb, rfl⟩, ?_⟩
  rintro s ⟨c, hc, rfl⟩
  exact Finset.sum_le_sum fun e _ =>
    mul_le_mul_of_nonneg_left (T.cutDemand_below_le S b hc e) (hw e)

open Classical in
/-- The cheapest cost is each size times the price of the edges that separate its sites. -/
theorem tree_cost_eq [Fintype V] [DecidableEq V] {I : Type*} [Fintype I] (S : I → Finset V)
    (b : I → ℝ) (w : T.Edge → ℝ) :
    ∑ e, w e * cutDemand S b (T.below e.1) =
      ∑ i, b i * ∑ e, (if Splits (S i) (T.below e.1) then w e else 0) := by
  unfold cutDemand
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> ring

end RootedTree

/-! ### Realization -/

/-- `c` is a mix of whole-unit capacities that are each feasible. -/
def Realizes {V E I : Type*} [Fintype E] [Fintype I] (src dst : E → V) (c : E → ℝ)
    (S : I → Finset V) (b : I → ℝ) : Prop :=
  ∃ (K : Type) (_ : Fintype K) (lam : K → ℝ) (x : K → E → ℕ), (∀ k, 0 ≤ lam k) ∧
    ∑ k, lam k = 1 ∧ (∀ k, CutFeasible src dst (fun e => (x k e : ℝ)) S b) ∧
      ∀ e, ∑ k, lam k * x k e ≤ c e

/-- **No realization from three sites.** On the complete network with `n ≥ 3` sites sharing one
unit object, half a unit around a cycle is feasible but is not a mix of feasible whole-unit
capacities. -/
theorem not_realizes_cycle (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    CutFeasible Prod.fst Prod.snd (cycleCapacity n) (fun _ : Unit => (univ : Finset (Fin n)))
        (fun _ => 1) ∧
      ¬ Realizes Prod.fst Prod.snd (cycleCapacity n) (fun _ : Unit => (univ : Finset (Fin n)))
        (fun _ => 1) := by
  refine ⟨cycle_feasible n, ?_⟩
  rintro ⟨K, _, lam, x, hlam, hsum, hx, hle⟩
  have hk : ∀ k, (n : ℝ) - 1 ≤ ∑ p, (x k p : ℝ) := fun k => by
    have := card_le_sum_add_one (hx k)
    rw [Fintype.card_fin] at this
    have h' : (n : ℝ) ≤ ((∑ p, x k p : ℕ) : ℝ) + 1 := by exact_mod_cast this
    push_cast at h'
    linarith
  have h1 : (n : ℝ) - 1 ≤ ∑ p, ∑ k, lam k * x k p := by
    rw [Finset.sum_comm]
    calc (n : ℝ) - 1 = ∑ k, lam k * ((n : ℝ) - 1) := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ k, lam k * ∑ p, (x k p : ℝ) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hk k) (hlam k)
      _ = ∑ k, ∑ p, lam k * x k p := by simp only [Finset.mul_sum]
  have h2 : ∑ p, ∑ k, lam k * x k p ≤ ∑ p, cycleCapacity n p :=
    Finset.sum_le_sum fun p _ => hle p
  rw [sum_cycleCapacity] at h2
  have h3 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- Two sites are on opposite sides of any cut that splits them. -/
theorem fin_two_of_splits {A : Set (Fin 2)} (h : Splits (univ : Finset (Fin 2)) A) :
    ((0 : Fin 2) ∈ A ↔ (1 : Fin 2) ∉ A) := by
  obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := h
  have h1 : (∃ v : Fin 2, v ∈ A) ∧ ∃ v : Fin 2, v ∉ A := ⟨⟨a, ha⟩, b, hb⟩
  rw [Fin.exists_fin_two, Fin.exists_fin_two] at h1
  tauto

open Classical in
/-- One unit on one edge between the two sites is feasible. -/
theorem single_feasible (p : Fin 2 × Fin 2) (hp : p.1 ≠ p.2) :
    CutFeasible Prod.fst Prod.snd (fun e => ((if e = p then 1 else 0 : ℕ) : ℝ))
      (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ => 1) := by
  intro A
  unfold cutDemand
  rw [Fintype.sum_unique]
  have hterm : ∀ e : Fin 2 × Fin 2, 0 ≤ (if Crosses Prod.fst Prod.snd A e then
      ((if e = p then 1 else 0 : ℕ) : ℝ) else 0) := fun e => by
    split_ifs <;> norm_num
  split_ifs with hs
  · have hcross : Crosses Prod.fst Prod.snd A p := by
      have h01 := fin_two_of_splits hs
      have hfin : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
      unfold Crosses
      rcases hfin p.1 with h1 | h1 <;> rcases hfin p.2 with h2 | h2 <;>
        rw [h1, h2] at hp ⊢ <;> first | exact absurd rfl hp | tauto
    calc (1 : ℝ) = (if Crosses Prod.fst Prod.snd A p then
          ((if p = p then 1 else 0 : ℕ) : ℝ) else 0) := by
          rw [ite_eq_left hcross, ite_eq_left rfl, Nat.cast_one]
      _ ≤ cutCapacity Prod.fst Prod.snd (fun e => ((if e = p then 1 else 0 : ℕ) : ℝ)) A :=
          Finset.single_le_sum (fun e _ => hterm e) (mem_univ p)
  · exact Finset.sum_nonneg fun e _ => hterm e

open Classical in
/-- **Two sites always realize.** On the complete network with two sites sharing one unit object,
every feasible nonnegative capacity is a mix of feasible whole-unit capacities. -/
theorem realizes_two {c : Fin 2 × Fin 2 → ℝ} (hc : ∀ p, 0 ≤ c p)
    (h : CutFeasible Prod.fst Prod.snd c (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ => 1)) :
    Realizes Prod.fst Prod.snd c (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ => 1) := by
  have hcut : 1 ≤ c (0, 1) + c (1, 0) := by
    have h0 := h {0}
    have hs : Splits (univ : Finset (Fin 2)) ({0} : Set (Fin 2)) :=
      ⟨⟨0, mem_univ _, rfl⟩, 1, mem_univ _, by simp⟩
    have hd : cutDemand (fun _ : Unit => (univ : Finset (Fin 2))) (fun _ => (1 : ℝ)) {0} = 1 := by
      unfold cutDemand
      rw [Fintype.sum_unique, ite_eq_left hs]
    have hcap : cutCapacity Prod.fst Prod.snd c {0} = c (0, 1) + c (1, 0) := by
      unfold cutCapacity
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [Crosses]
    linarith
  set t := c (0, 1) + c (1, 0) with ht
  have htpos : 0 < t := by linarith
  refine ⟨Bool, inferInstance, fun k => if k then c (0, 1) / t else c (1, 0) / t,
    fun k e => if k then (if e = (0, 1) then 1 else 0) else (if e = (1, 0) then 1 else 0),
    fun k => ?_, ?_, fun k => ?_, fun e => ?_⟩
  · cases k
    · exact div_nonneg (hc _) htpos.le
    · exact div_nonneg (hc _) htpos.le
  · rw [Fintype.sum_bool]
    show c (0, 1) / t + c (1, 0) / t = 1
    rw [← add_div, div_eq_one_iff_eq htpos.ne']
  · cases k
    · exact single_feasible (1, 0) (by decide)
    · exact single_feasible (0, 1) (by decide)
  · rw [Fintype.sum_bool]
    show c (0, 1) / t * ((if e = (0, 1) then 1 else 0 : ℕ) : ℝ) +
      c (1, 0) / t * ((if e = (1, 0) then 1 else 0 : ℕ) : ℝ) ≤ c e
    by_cases h1 : e = (0, 1)
    · subst h1
      have hne : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 0) := by decide
      rw [ite_eq_left rfl, ite_eq_right hne, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
        add_zero, div_le_iff₀ htpos]
      nlinarith [mul_nonneg (hc (0, 1)) (sub_nonneg.mpr hcut)]
    · by_cases h2 : e = (1, 0)
      · subst h2
        rw [ite_eq_right h1, ite_eq_left rfl, Nat.cast_one, Nat.cast_zero, mul_one, mul_zero,
          zero_add, div_le_iff₀ htpos]
        nlinarith [mul_nonneg (hc (1, 0)) (sub_nonneg.mpr hcut)]
      · rw [ite_eq_right h1, ite_eq_right h2, Nat.cast_zero, mul_zero, mul_zero, add_zero]
        exact hc e

end

end EnergyLib.SliceBound
