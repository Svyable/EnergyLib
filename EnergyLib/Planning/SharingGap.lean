-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.SliceBound
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Whole units against fractions when every site shares one object

One object of size `1` is shared by all `n` sites, so every cut that leaves sites on both sides
needs capacity `1`. Every edge costs `1`.

* `half_card_le_of_feasible`: on any network, a feasible fractional capacity costs at least
  `n / 2`. Each site alone is a cut, and each edge is counted by at most two of these cuts.
* `card_le_sum_add_one`: capacities in whole units cost at least `n - 1`, because the edges that
  carry capacity must connect all the sites.
* `isLeast_complete` and `isLeast_complete_nat`: on the complete network both bounds are exact.
  Half a unit around a cycle through all sites is feasible and costs `n / 2`; one unit along a
  path costs `n - 1`. So whole units cost `2 - 2 / n` times as much, and the ratio tends to `2`.
* `collinear_slices_lt_cuts`: three sites at `0`, `1`, `2` on a line, joined in a triangle.
  Every bound from one direction, as in `sum_mul_width_le`, gives at most `1`, while the cheapest
  feasible network costs `3 / 2`. So the cut conditions can be strictly stronger than every
  slicing certificate, even for one object.

The gap `2 - 2 / n` is the classical integrality gap of the cut relaxation for Steiner trees when
every site is a terminal; the cycle allocation is the standard example.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace EnergyLib.SliceBound

noncomputable section

variable {V E : Type*}

/-- Each edge crosses the cut of one site only if that site is one of its ends. -/
theorem eq_or_eq_of_crosses_singleton {src dst : E → V} {v : V} {e : E}
    (h : Crosses src dst {v} e) : v = src e ∨ v = dst e := by
  by_contra hne
  push Not at hne
  have h1 : src e ∉ ({v} : Set V) := fun h' => hne.1 (Set.mem_singleton_iff.mp h').symm
  have h2 : dst e ∉ ({v} : Set V) := fun h' => hne.2 (Set.mem_singleton_iff.mp h').symm
  exact h1 (h.mpr h2)

open Classical in
/-- Adding the cuts of single sites counts each edge at most twice. -/
theorem sum_cutCapacity_singleton_le [Fintype V] [DecidableEq V] [Fintype E] (src dst : E → V)
    (c : E → ℝ) (hc : ∀ e, 0 ≤ c e) :
    ∑ v, cutCapacity src dst c {v} ≤ 2 * ∑ e, c e := by
  unfold cutCapacity
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  have key : ∀ v, (if Crosses src dst {v} e then c e else 0) ≤
      (if v = src e then c e else 0) + (if v = dst e then c e else 0) := by
    intro v
    by_cases h : Crosses src dst {v} e
    · rw [ite_eq_left h]
      rcases eq_or_eq_of_crosses_singleton h with h1 | h1
      · rw [ite_eq_left h1]
        split_ifs <;> linarith [hc e]
      · rw [ite_eq_left h1]
        split_ifs <;> linarith [hc e]
    · rw [ite_eq_right h]
      split_ifs <;> linarith [hc e]
  calc ∑ v, (if Crosses src dst {v} e then c e else 0)
      ≤ ∑ v, ((if v = src e then c e else 0) + (if v = dst e then c e else 0)) :=
        Finset.sum_le_sum fun v _ => key v
    _ = 2 * c e := by
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ite_eq_left (mem_univ _),
          ite_eq_left (mem_univ _)]
        ring

/-- If every single site needs capacity `1`, the total is at least half the number of sites. -/
theorem half_card_le_sum [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V} {c : E → ℝ}
    (hc : ∀ e, 0 ≤ c e) (h : ∀ v, 1 ≤ cutCapacity src dst c {v}) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ e, c e := by
  have h1 := sum_cutCapacity_singleton_le src dst c hc
  have h2 := Finset.sum_le_sum (s := univ) (f := fun _ => (1 : ℝ))
    (g := fun v => cutCapacity src dst c {v}) fun v _ => h v
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h2
  linarith

/-- An object shared by all sites has to cross the cut of any one site. -/
theorem cutDemand_all_singleton [Fintype V] {v w : V} (hw : w ≠ v) :
    cutDemand (fun _ : Unit => (univ : Finset V)) (fun _ => (1 : ℝ)) {v} = 1 := by
  unfold cutDemand
  rw [Fintype.sum_unique, ite_eq_left ⟨⟨v, mem_univ v, Set.mem_singleton v⟩, w, mem_univ w,
    Set.mem_singleton_iff.not.mpr hw⟩]

/-- **Fractional bound.** Sharing one unit object across `n ≥ 2` sites needs total capacity at
least `n / 2` on any network. -/
theorem half_card_le_of_feasible [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}
    {c : E → ℝ} (hc : ∀ e, 0 ≤ c e) (hV : 2 ≤ Fintype.card V)
    (h : CutFeasible src dst c (fun _ : Unit => (univ : Finset V)) (fun _ => 1)) :
    (Fintype.card V : ℝ) / 2 ≤ ∑ e, c e :=
  half_card_le_sum hc fun v => by
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card hV v
    exact (cutDemand_all_singleton hw).symm.le.trans (h {v})

/-- The sites joined by the edges that carry some capacity. -/
def supportGraph (src dst : E → V) (c : E → ℕ) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => ∃ e, c e ≠ 0 ∧ src e = u ∧ dst e = v

/-- **Whole units.** Sharing one unit object across `n` sites with capacities in whole units
needs at least `n - 1` units. -/
theorem card_le_sum_add_one [Fintype V] [DecidableEq V] [Fintype E] {src dst : E → V}
    {c : E → ℕ}
    (h : CutFeasible src dst (fun e => (c e : ℝ)) (fun _ : Unit => (univ : Finset V))
      (fun _ => 1)) :
    Fintype.card V ≤ ∑ e, c e + 1 := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · simp
  have hconn : (supportGraph src dst c).Connected := by
    refine ⟨fun u v => ?_⟩
    by_contra huv
    have hsplit : Splits (univ : Finset V) {w | (supportGraph src dst c).Reachable u w} :=
      ⟨⟨u, mem_univ u, SimpleGraph.Reachable.refl (G := supportGraph src dst c) u⟩,
        v, mem_univ v, huv⟩
    have hdem : cutDemand (fun _ : Unit => (univ : Finset V)) (fun _ => (1 : ℝ))
        {w | (supportGraph src dst c).Reachable u w} = 1 := by
      unfold cutDemand
      rw [Fintype.sum_unique, ite_eq_left hsplit]
    obtain ⟨e, hcross, hce⟩ : ∃ e, Crosses src dst {w | (supportGraph src dst c).Reachable u w} e ∧
        c e ≠ 0 := by
      by_contra hne
      push Not at hne
      have h0 : cutCapacity src dst (fun e => (c e : ℝ))
          {w | (supportGraph src dst c).Reachable u w} = 0 :=
        Finset.sum_eq_zero fun e _ => by
          split_ifs with hx
          · exact Nat.cast_eq_zero.mpr (hne e hx)
          · rfl
      have := h {w | (supportGraph src dst c).Reachable u w}
      rw [hdem, h0] at this
      norm_num at this
    unfold Crosses at hcross
    have hne : src e ≠ dst e := by
      intro heq
      rw [heq] at hcross
      tauto
    have hadj : (supportGraph src dst c).Adj (src e) (dst e) := ⟨hne, Or.inl ⟨e, hce, rfl, rfl⟩⟩
    by_cases hs : src e ∈ {w | (supportGraph src dst c).Reachable u w}
    · exact hcross.mp hs (SimpleGraph.Reachable.trans hs hadj.reachable)
    · have hd : dst e ∈ {w | (supportGraph src dst c).Reachable u w} :=
        not_not.mp (mt hcross.mpr hs)
      exact hs (SimpleGraph.Reachable.trans hd hadj.symm.reachable)
  have hcard := hconn.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← SimpleGraph.coe_edgeFinset,
    Set.ncard_coe_finset] at hcard
  have hsub : (supportGraph src dst c).edgeFinset ⊆
      (univ.filter fun e => c e ≠ 0).image fun e => s(src e, dst e) := by
    intro x hx
    rw [SimpleGraph.mem_edgeFinset] at hx
    induction x using Sym2.ind with
    | h u v =>
      rw [SimpleGraph.mem_edgeSet] at hx
      obtain ⟨-, ⟨e, hce, rfl, rfl⟩ | ⟨e, hce, rfl, rfl⟩⟩ := hx
      · exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, hce⟩, rfl⟩
      · exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_univ e, hce⟩, Sym2.eq_swap⟩
  have hcount : (univ.filter fun e => c e ≠ 0).card ≤ ∑ e, c e := by
    rw [Finset.card_filter]
    exact Finset.sum_le_sum fun e _ => by
      split_ifs with he
      · exact Nat.one_le_iff_ne_zero.mpr he
      · exact Nat.zero_le _
  have := (Finset.card_le_card hsub).trans Finset.card_image_le
  omega

/-! ### The complete network -/

open Fin.NatCast in
/-- Going round `Fin n` from a site in `A` to a site outside `A`, some step leaves `A`. -/
theorem exists_leave {n : ℕ} [NeZero n] {A : Set (Fin n)} {a b : Fin n} (ha : a ∈ A)
    (hb : b ∉ A) : ∃ i, i ∈ A ∧ i + 1 ∉ A := by
  by_contra h
  push Not at h
  have hall : ∀ m : ℕ, a + (m : Fin n) ∈ A := by
    intro m
    induction m with
    | zero => simpa using ha
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc]
      exact h _ ih
  apply hb
  simpa using hall (b - a).val

/-- Half a unit on each edge `(i, i + 1)` of the complete network: a cycle through all sites. -/
def cycleCapacity (n : ℕ) [NeZero n] (p : Fin n × Fin n) : ℝ :=
  if p.2 = p.1 + 1 then 1 / 2 else 0

theorem cycleCapacity_nonneg (n : ℕ) [NeZero n] (p : Fin n × Fin n) : 0 ≤ cycleCapacity n p := by
  unfold cycleCapacity
  split_ifs <;> norm_num

open Classical in
/-- Every cut that splits the sites crosses the cycle twice. -/
theorem cycle_feasible (n : ℕ) [NeZero n] :
    CutFeasible Prod.fst Prod.snd (cycleCapacity n) (fun _ : Unit => (univ : Finset (Fin n)))
      (fun _ => 1) := by
  intro A
  have hterm : ∀ p, 0 ≤ (if Crosses Prod.fst Prod.snd A p then cycleCapacity n p else 0) :=
    fun p => by
      split_ifs
      · exact cycleCapacity_nonneg n p
      · exact le_rfl
  unfold cutDemand
  rw [Fintype.sum_unique]
  split_ifs with hs
  · obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := hs
    obtain ⟨i, hi, hi1⟩ := exists_leave ha hb
    obtain ⟨j, hj, hj1⟩ := exists_leave (A := Aᶜ) hb (not_not.mpr ha)
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    have hpair : (i, i + 1) ≠ (j, j + 1) := fun h => hij (congrArg Prod.fst h)
    have hci : (if Crosses Prod.fst Prod.snd A (i, i + 1) then cycleCapacity n (i, i + 1) else 0)
        = 1 / 2 := by
      rw [ite_eq_left (show Crosses Prod.fst Prod.snd A (i, i + 1) from iff_of_true hi hi1)]
      simp [cycleCapacity]
    have hcj : (if Crosses Prod.fst Prod.snd A (j, j + 1) then cycleCapacity n (j, j + 1) else 0)
        = 1 / 2 := by
      rw [ite_eq_left (show Crosses Prod.fst Prod.snd A (j, j + 1) from
        iff_of_false hj (not_not.mpr (not_not.mp hj1)))]
      simp [cycleCapacity]
    unfold cutCapacity
    calc (1 : ℝ) = ∑ p ∈ {(i, i + 1), (j, j + 1)},
          (if Crosses Prod.fst Prod.snd A p then cycleCapacity n p else 0) := by
          rw [Finset.sum_pair hpair, hci, hcj]
          norm_num
      _ ≤ ∑ p, (if Crosses Prod.fst Prod.snd A p then cycleCapacity n p else 0) :=
          Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => hterm p
  · exact Finset.sum_nonneg fun p _ => hterm p

theorem sum_cycleCapacity (n : ℕ) [NeZero n] : ∑ p, cycleCapacity n p = n / 2 := by
  have h1 : ∀ i : Fin n, ∑ j : Fin n, cycleCapacity n (i, j) = 1 / 2 := by
    intro i
    dsimp only [cycleCapacity]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Fractional optimum of the complete network.** For `n ≥ 2` sites sharing one unit object,
the cheapest feasible capacity costs exactly `n / 2`. -/
theorem isLeast_complete (n : ℕ) [NeZero n] (hn : 2 ≤ n) :
    IsLeast {s : ℝ | ∃ c : Fin n × Fin n → ℝ, (∀ p, 0 ≤ c p) ∧
      CutFeasible Prod.fst Prod.snd c (fun _ : Unit => (univ : Finset (Fin n))) (fun _ => 1) ∧
      s = ∑ p, c p} (n / 2) := by
  refine ⟨⟨cycleCapacity n, cycleCapacity_nonneg n, cycle_feasible n,
    (sum_cycleCapacity n).symm⟩, ?_⟩
  rintro s ⟨c, hc, h, rfl⟩
  have := half_card_le_of_feasible hc (by rw [Fintype.card_fin]; exact hn) h
  rwa [Fintype.card_fin] at this

/-- Along the path `0, 1, …, m`, some step leaves any set that holds some sites but not all. -/
theorem exists_crossing_of_splits {m : ℕ} {A : Set (Fin (m + 1))} {a b : Fin (m + 1)}
    (ha : a ∈ A) (hb : b ∉ A) : ∃ i : Fin m, (i.castSucc ∈ A ↔ i.succ ∉ A) := by
  by_contra h
  have hc : ∀ i : Fin m, i.castSucc ∈ A ↔ i.succ ∈ A := fun i => by
    by_contra hne
    exact h ⟨i, by tauto⟩
  have hall : ∀ v : Fin (m + 1), v ∈ A ↔ (0 : Fin (m + 1)) ∈ A := fun v => by
    induction v using Fin.induction with
    | zero => exact Iff.rfl
    | succ i ih => exact (hc i).symm.trans ih
  exact hb ((hall b).mpr ((hall a).mp ha))

/-- One unit on each edge `(i, i + 1)` of the complete network with `i` not the last site. -/
def pathCapacity (m : ℕ) (p : Fin (m + 1) × Fin (m + 1)) : ℕ :=
  if p.2 = p.1 + 1 ∧ p.1 ≠ Fin.last m then 1 else 0

open Classical in
theorem path_feasible (m : ℕ) :
    CutFeasible Prod.fst Prod.snd (fun p => (pathCapacity m p : ℝ))
      (fun _ : Unit => (univ : Finset (Fin (m + 1)))) (fun _ => 1) := by
  intro A
  have hterm : ∀ p, 0 ≤ (if Crosses Prod.fst Prod.snd A p then (pathCapacity m p : ℝ) else 0) :=
    fun p => by
      split_ifs
      · exact Nat.cast_nonneg _
      · exact le_rfl
  unfold cutDemand
  rw [Fintype.sum_unique]
  split_ifs with hs
  · obtain ⟨⟨a, -, ha⟩, b, -, hb⟩ := hs
    obtain ⟨i, hi⟩ := exists_crossing_of_splits ha hb
    have hone : pathCapacity m (i.castSucc, i.succ) = 1 := by
      unfold pathCapacity
      exact ite_eq_left ⟨Fin.coeSucc_eq_succ.symm, Fin.castSucc_ne_last i⟩
    calc (1 : ℝ) = (if Crosses Prod.fst Prod.snd A (i.castSucc, i.succ) then
          (pathCapacity m (i.castSucc, i.succ) : ℝ) else 0) := by
          rw [ite_eq_left (show Crosses Prod.fst Prod.snd A (i.castSucc, i.succ) from hi), hone,
            Nat.cast_one]
      _ ≤ cutCapacity Prod.fst Prod.snd (fun p => (pathCapacity m p : ℝ)) A :=
          Finset.single_le_sum (fun p _ => hterm p) (mem_univ _)
  · exact Finset.sum_nonneg fun p _ => hterm p

theorem sum_pathCapacity (m : ℕ) : ∑ p, pathCapacity m p = m := by
  have h1 : ∀ i : Fin (m + 1), ∑ j, pathCapacity m (i, j) = if i ≠ Fin.last m then 1 else 0 := by
    intro i
    dsimp only [pathCapacity]
    simp only [ite_and]
    rw [Finset.sum_ite_eq', ite_eq_left (mem_univ _)]
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun i _ => h1 i, ← Finset.card_filter,
    Finset.filter_ne', Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin]
  simp

/-- **Whole-unit optimum of the complete network.** For `m + 1` sites sharing one unit object,
the cheapest feasible capacity in whole units costs exactly `m`. -/
theorem isLeast_complete_nat (m : ℕ) :
    IsLeast {s : ℕ | ∃ c : Fin (m + 1) × Fin (m + 1) → ℕ,
      CutFeasible Prod.fst Prod.snd (fun p => (c p : ℝ))
        (fun _ : Unit => (univ : Finset (Fin (m + 1)))) (fun _ => 1) ∧ s = ∑ p, c p} m := by
  refine ⟨⟨pathCapacity m, path_feasible m, (sum_pathCapacity m).symm⟩, ?_⟩
  rintro s ⟨c, h, rfl⟩
  have := card_le_sum_add_one h
  rw [Fintype.card_fin] at this
  omega

/-! ### Slices can be strictly weaker than cuts -/

/-- A weight on one direction that prices every edge at most `M` gives a bound of at most `M`. -/
theorem mul_width_le_of_forall {S : Finset V} (t : V → ℝ) {lam M : ℝ} (hlam : 0 ≤ lam)
    (hM : 0 ≤ M) (h : ∀ u ∈ S, ∀ v ∈ S, lam * |t u - t v| ≤ M) : lam * width S t ≤ M := by
  by_cases hS : S.Nonempty
  · obtain ⟨u, hu, hu'⟩ := Finset.exists_mem_eq_sup' hS t
    obtain ⟨v, hv, hv'⟩ := Finset.exists_mem_eq_inf' hS t
    rw [width, dite_eq_left hS, hu', hv']
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) hlam).trans (h u hu v hv)
  · rw [width, dite_eq_right hS, mul_zero]
    exact hM

/-- **Falsifier.** Three sites at `0`, `1`, `2` on a line, every edge of cost `1`. Every slicing
certificate `lam ≥ 0` with `lam * |t u - t v| ≤ 1` on all edges proves at most `1`, while the
cheapest feasible network costs `3 / 2`. -/
theorem collinear_slices_lt_cuts :
    (∀ lam : ℝ, 0 ≤ lam → (∀ u v : Fin 3, lam * |((u : ℕ) : ℝ) - ((v : ℕ) : ℝ)| ≤ 1) →
      lam * width univ (fun v : Fin 3 => ((v : ℕ) : ℝ)) ≤ 1) ∧
    IsLeast {s : ℝ | ∃ c : Fin 3 × Fin 3 → ℝ, (∀ p, 0 ≤ c p) ∧
      CutFeasible Prod.fst Prod.snd c (fun _ : Unit => (univ : Finset (Fin 3))) (fun _ => 1) ∧
      s = ∑ p, c p} (3 / 2) := by
  refine ⟨fun lam hlam h => mul_width_le_of_forall _ hlam zero_le_one fun u _ v _ => h u v, ?_⟩
  have := isLeast_complete 3 (by norm_num)
  rwa [show ((3 : ℕ) : ℝ) / 2 = 3 / 2 by norm_num] at this

end

end EnergyLib.SliceBound
