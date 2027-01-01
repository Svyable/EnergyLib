-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.OutagePanel

/-!
# Searching for outage witnesses without enumerating regions

For a single realized network a maximizing cut oracle suffices. Query where
two known lines cross. If the answer is strictly higher, its size is strictly
intermediate. Otherwise the two lines cover the whole size interval. Count
one oracle call per comparison. The search works with arbitrary tie breaking.

The isolated-grid results below separate one possible event per vertex from
two, when the number of simultaneous events is part of the input.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Contingencies.Search

open Finset EnergyLib.Reliability.FleetSecurity

variable {ι J : Type*} [Fintype ι] [DecidableEq ι]
  (d : ι → ℝ) (C : ι → ι → ℝ)

/-- Only a maximizing region is needed. A matching dispatch certifies it. -/
def Oracle (pick : ℝ → Finset ι) : Prop :=
  ∀ (b : ℝ) (S : Finset ι), gap d C b S ≤ gap d C b (pick b)

theorem oracle_of_dispatch (pick : ℝ → Finset ι)
    (h : ∀ b, ∃ f, Box C f ∧ excess d f b = gap d C b (pick b)) :
    Oracle d C pick := by
  intro b S
  obtain ⟨f, hf, he⟩ := h b
  exact (gap_le_excess d hf b S).trans he.le

/-- A maximizing region exists at every query, including disconnected grids. -/
theorem oracle_exists (hC : 0 ≤ C) : ∃ pick, Oracle d C pick := by
  obtain ⟨f, hf⟩ := exists_balanced d C hC
  exact ⟨island d f, oracle_of_dispatch d C _ fun b => ⟨f, hf.1, (island_eq hf b).symm⟩⟩

/-- Moving right favors the smaller slope magnitude. -/
theorem shift_gap {S T : Finset ι} {x y : ℝ} (hc : S.card ≤ T.card) (hxy : x ≤ y)
    (h : gap d C x T ≤ gap d C x S) : gap d C y T ≤ gap d C y S := by
  have hmul := mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hc : (S.card : ℝ) ≤ T.card)) (sub_nonneg.mpr hxy)
  rw [gap_affine d C x T, gap_affine d C x S] at h
  rw [gap_affine d C y T, gap_affine d C y S]
  linarith only [hmul, h]

/-- Moving left favors the larger slope magnitude. -/
theorem shift_back {S T : Finset ι} {x y : ℝ} (hc : S.card ≤ T.card) (hxy : x ≤ y)
    (h : gap d C y S ≤ gap d C y T) : gap d C x S ≤ gap d C x T := by
  have hmul := mul_nonneg
    (sub_nonneg.mpr (Nat.cast_le.mpr hc : (S.card : ℝ) ≤ T.card)) (sub_nonneg.mpr hxy)
  rw [gap_affine d C y S, gap_affine d C y T] at h
  rw [gap_affine d C x S, gap_affine d C x T]
  linarith only [hmul, h]

/-- A cut known to maximize the gap at some allowance. -/
def Supported (S : Finset ι) : Prop :=
  ∃ b : ℝ, ∀ T, gap d C b T ≤ gap d C b S

def crossing (L R : Finset ι) : ℝ :=
  (gap d C 0 R - gap d C 0 L) / ((R.card : ℝ) - L.card)

theorem crossing_eq {L R : Finset ι} (hlr : L.card < R.card) :
    gap d C (crossing d C L R) L = gap d C (crossing d C L R) R := by
  have hp : 0 < (R.card : ℝ) - L.card := sub_pos.mpr (Nat.cast_lt.mpr hlr)
  have he : crossing d C L R * ((R.card : ℝ) - L.card) = gap d C 0 R - gap d C 0 L :=
    div_mul_cancel₀ _ hp.ne'
  rw [gap_affine d C _ L, gap_affine d C _ R]
  linarith only [he]

/-- A strict improvement requires an unused slope, regardless of ties. -/
theorem split_size {L R M : Finset ι} (hL : L = ∅ ∨ Supported d C L)
    (hR : R = univ ∨ Supported d C R) (hlr : L.card < R.card)
    (hm : gap d C (crossing d C L R) L < gap d C (crossing d C L R) M) :
    L.card < M.card ∧ M.card < R.card := by
  let x := crossing d C L R
  have he : gap d C x L = gap d C x R := crossing_eq d C hlr
  have hm' : gap d C x R < gap d C x M := he.symm.trans_lt hm
  have hp : 0 < (R.card : ℝ) - L.card := sub_pos.mpr (Nat.cast_lt.mpr hlr)
  constructor
  · by_contra! h
    rcases hL with rfl | ⟨y, hy⟩
    · have h0 : M = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      exact hm.ne (congrArg (gap d C x) h0.symm)
    have hxy : x ≤ y := by
      by_contra! hbad
      have hu := hy R
      rw [gap_affine d C y R, gap_affine d C y L] at hu
      rw [gap_affine d C x L, gap_affine d C x R] at he
      linarith only [he, hu, mul_pos hp (sub_pos.mpr hbad)]
    exact hm.not_ge (shift_back d C h hxy (hy M))
  · by_contra! h
    rcases hR with rfl | ⟨y, hy⟩
    · have hu : (univ : Finset ι) = M := (eq_of_subset_of_card_le (subset_univ M) h).symm
      exact hm'.ne (congrArg (gap d C x) hu)
    have hyx : y ≤ x := by
      by_contra! hbad
      have hu := hy L
      rw [gap_affine d C y L, gap_affine d C y R] at hu
      rw [gap_affine d C x L, gap_affine d C x R] at he
      linarith only [he, hu, mul_pos hp (sub_pos.mpr hbad)]
    exact hm'.not_ge (shift_gap d C h hyx (hy M))

/-- Return the retained cuts and the number of calls to the oracle.
Fuel equal to the size difference suffices. -/
def scan (pick : ℝ → Finset ι) : ℕ → Finset ι → Finset ι → Finset (Finset ι) × ℕ
  | 0, L, R => ({L, R}, 0)
  | n + 1, L, R =>
    let x := crossing d C L R
    let M := pick x
    if gap d C x L < gap d C x M then
      let a := scan pick n L M
      let b := scan pick n M R
      (a.1 ∪ b.1, a.2 + b.2 + 1)
    else ({L, R}, 1)

theorem scan_spec {pick : ℝ → Finset ι} (hpick : Oracle d C pick)
    (fuel : ℕ) (L R : Finset ι) (hL : L = ∅ ∨ Supported d C L)
    (hR : R = univ ∨ Supported d C R) (hlr : L.card < R.card)
    (hf : R.card ≤ L.card + fuel) :
    (scan d C pick fuel L R).2 + 1 ≤ 2 * (R.card - L.card) ∧
    ∀ T : Finset ι, L.card ≤ T.card → T.card ≤ R.card →
      ∀ b, ∃ U ∈ (scan d C pick fuel L R).1, gap d C b T ≤ gap d C b U := by
  induction fuel generalizing L R with
  | zero => omega
  | succ n ih =>
    let x := crossing d C L R
    let M := pick x
    by_cases h : gap d C x L < gap d C x M
    · obtain ⟨hl, hr⟩ := split_size d C hL hR hlr h
      have hs : Supported d C M := ⟨x, hpick x⟩
      obtain ⟨a, ha⟩ := ih L M hL (Or.inr hs) hl (by omega)
      obtain ⟨b, hb⟩ := ih M R (Or.inr hs) hR hr (by omega)
      unfold M x at h
      simp only [scan, ite_eq_left h]
      refine ⟨?_, fun T lt tr y => ?_⟩
      · change (scan d C pick n L M).2 + (scan d C pick n M R).2 + 1 + 1 ≤ _
        omega
      · rcases le_total T.card M.card with ht | ht
        · obtain ⟨U, hu, he⟩ := ha T lt ht y
          exact ⟨U, mem_union.mpr (Or.inl hu), he⟩
        · obtain ⟨U, hu, he⟩ := hb T ht tr y
          exact ⟨U, mem_union.mpr (Or.inr hu), he⟩
    · unfold M x at h
      simp only [scan, ite_eq_right h]
      refine ⟨?_, fun T lt tr y => ?_⟩
      · omega
      · have hu : gap d C x T ≤ gap d C x L := (hpick x T).trans (le_of_not_gt h)
        rcases le_total x y with hxy | hyx
        · exact ⟨L, mem_insert_self _ _, shift_gap d C lt hxy hu⟩
        · exact ⟨R, mem_insert_of_mem (mem_singleton_self _),
            shift_back d C tr hyx (hu.trans_eq (crossing_eq d C hlr))⟩

/-- At most 2n − 1 ordinary cut queries decide all budgets and allowances
on a nonempty realized network. The oracle may break ties arbitrarily. -/
theorem scan_budget [Nonempty ι] (hC : 0 ≤ C) {pick : ℝ → Finset ι}
    (hpick : Oracle d C pick) :
    (scan d C pick (Fintype.card ι) ∅ univ).2 + 1 ≤ 2 * Fintype.card ι ∧
    ∀ b L : ℝ, (∃ f, Box C f ∧ excess d f b ≤ L) ↔
      ∀ U ∈ (scan d C pick (Fintype.card ι) ∅ univ).1, gap d C b U ≤ L := by
  obtain ⟨hc, hdom⟩ := scan_spec d C hpick (Fintype.card ι) ∅ univ (Or.inl rfl)
    (Or.inl rfl) (by simpa using (Fintype.card_pos (α := ι))) (by simp)
  refine ⟨by simpa using hc, fun b L => ?_⟩
  rw [EnergyLib.Grid.budget_iff d C hC b L]
  refine ⟨fun h U _ => h U, fun h T => ?_⟩
  obtain ⟨U, hu, he⟩ := hdom T (by simp) (card_le_card (subset_univ T)) b
  exact he.trans (h U hu)

/-- Exact redispatch decisions using only the searched cuts in each scenario. -/
theorem robust_scan [Nonempty ι] (shock : J → ι → ℝ) (loss : J → ι → ι → ℝ)
    (k : ℕ) (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F)
    (pick : Finset J → ℝ → Finset ι)
    (hp : ∀ F : Finset J, F.card ≤ k →
      Oracle (postD d shock F) (postC C loss F) (pick F)) (b L : ℝ) :
    (∀ F : Finset J, F.card ≤ k → Meets d C shock loss F b L) ↔
    ∀ F : Finset J, F.card ≤ k →
      ∀ U ∈ (scan (postD d shock F) (postC C loss F) (pick F) (Fintype.card ι) ∅ univ).1,
        gap (postD d shock F) (postC C loss F) b U ≤ L := by
  exact forall_congr' fun F => forall_congr' fun hf =>
    (scan_budget _ _ (hC F hf) (hp F hf)).2 b L

section SeparateEvents
omit [DecidableEq ι]

variable (shock : J → ι → ℝ)

theorem isolated (F : Finset J) (b L : ℝ) :
    Meets d 0 shock 0 F b L ↔ excess (postD d shock F) 0 b ≤ L := by
  have hC : postC (0 : ι → ι → ℝ) 0 F = 0 := by
    funext u i
    simp [postC]
  unfold Meets
  rw [hC]
  constructor
  · rintro ⟨f, hf, he⟩
    have h : f = 0 := le_antisymm hf.2 hf.1
    rwa [h] at he
  · exact fun h => ⟨0, ⟨le_rfl, le_rfl⟩, h⟩

/-- At most one event affects any one bus. Each event may affect many buses. -/
def Separate : Prop :=
  ∀ i j l, shock j i ≠ 0 → shock l i ≠ 0 → j = l

def gain (b : ℝ) (j : J) : ℝ :=
  ∑ i, (max 0 (d i + shock j i - b) - max 0 (d i - b))

theorem additive (hs : Separate shock) (F : Finset J) (b : ℝ) :
    excess (postD d shock F) 0 b = excess d 0 b + ∑ j ∈ F, gain d shock b j := by
  simp only [excess, residual, Pi.zero_apply, sub_self, sum_const_zero, add_zero, gain]
  rw [sum_comm (s := F), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold postD
  by_cases h : ∃ j ∈ F, shock j i ≠ 0
  · obtain ⟨j, hj, hp⟩ := h
    have hz (l : J) (_ : l ∈ F) (hl : l ≠ j) : shock l i = 0 :=
      Classical.byContradiction fun hn => hl (hs i l j hn hp)
    rw [sum_eq_single_of_mem j hj hz, sum_eq_single_of_mem j hj]
    · ring
    · intro l hl hn
      simp [hz l hl hn]
  · have hz (j : J) (hj : j ∈ F) : shock j i = 0 :=
      Classical.byContradiction fun hn => h ⟨j, hj, hn⟩
    rw [sum_eq_zero hz, sum_eq_zero (s := F)]
    · simp
    · intro j hj
      simp [hz j hj]

/-- With separate events, sorting the positive gains once gives a worst
event set and a scalar certificate at any allowance, even for variable k. -/
theorem separate_iff [Fintype J] (hs : Separate shock) (k : ℕ) (b : ℝ) :
    ∃ F : Finset J, ∃ t : ℝ, Certificate (gain d shock b) k F t ∧
      excess (postD d shock F) 0 b = excess d 0 b + thresholdCost (gain d shock b) k t ∧
      ∀ L : ℝ, (∀ G : Finset J, G.card ≤ k → Meets d 0 shock 0 G b L) ↔
        excess d 0 b + thresholdCost (gain d shock b) k t ≤ L := by
  obtain ⟨F, t, hc, _⟩ := exists_certificate (gain d shock b) k
  have he := additive d shock hs F b
  rw [loss_eq_threshold (gain d shock b) k hc] at he
  refine ⟨F, t, hc, he, fun L => ⟨fun h => he.symm.le.trans
    ((isolated d shock F b L).mp (h F hc.1)), fun h G hg => ?_⟩⟩
  rw [isolated, additive d shock hs]
  exact (add_le_add le_rfl (loss_le_threshold (gain d shock b) k G hg hc.2.1)).trans h

end SeparateEvents

section PairEvents

variable [DecidableEq J] (R : J → J → Prop) [DecidableRel R]

/-- Events are graph vertices. Buses are ordered pairs. A diagonal bus
receives two units from its single endpoint. -/
def pairShock (j : J) (p : J × J) : ℝ :=
  if p.1 = p.2 ∨ R p.1 p.2 then
    (if j = p.1 then 1 else 0) + (if j = p.2 then 1 else 0)
  else 0

theorem at_most_two (j : J) (p : J × J) (h : pairShock R j p ≠ 0) :
    j = p.1 ∨ j = p.2 := by
  by_contra! hn
  simp [pairShock, hn.1, hn.2] at h

def active (F : Finset J) : Finset (J × J) :=
  (F ×ˢ F).filter fun p => p.1 = p.2 ∨ R p.1 p.2

theorem pair_count [Fintype J] (F : Finset J) :
    excess (postD 0 (pairShock R) F) 0 1 = ((active R F).card : ℝ) := by
  let f (p : J × J) := max 0 (residual (postD 0 (pairShock R) F) 0 p - 1)
  have each (p : J × J) : f p = if p ∈ active R F then 1 else 0 := by
    by_cases he : p.1 = p.2 ∨ R p.1 p.2
    · by_cases hu : p.1 ∈ F <;> by_cases hv : p.2 ∈ F <;>
        norm_num [f, residual, postD, pairShock, he, sum_add_distrib, hu, hv, active,
          max_def]
    · norm_num [f, residual, postD, pairShock, he, active, max_def]
  change (∑ p, f p) = _
  rw [← sum_subset (f := f) (subset_univ (active R F))
    (fun p _ hp => by simp [each, hp])]
  calc
    _ = ∑ _p ∈ active R F, (1 : ℝ) :=
      sum_congr rfl fun p hp => by simp [each, hp]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- Exact finite reduction. For an undirected graph a k-clique exists iff
some set of at most k events violates this one isolated-grid budget. -/
theorem clique_iff_violation [Fintype J] (k : ℕ) :
    (∃ F : Finset J, F.card = k ∧ ∀ u ∈ F, ∀ v ∈ F, u ≠ v → R u v) ↔
    ¬ (∀ F : Finset J, F.card ≤ k →
      Meets 0 0 (pairShock R) 0 F 1 ((k : ℝ) ^ 2 - 1)) := by
  have fail (F : Finset J) :
      ¬ Meets 0 0 (pairShock R) 0 F 1 ((k : ℝ) ^ 2 - 1) ↔
        k * k ≤ (active R F).card := by
    rw [isolated, pair_count, not_le, sq, sub_lt_iff_lt_add]
    have h : (k : ℝ) * k < ((active R F).card : ℝ) + 1 ↔ k * k < (active R F).card + 1 := by
      exact_mod_cast Iff.rfl
    rw [h, Nat.lt_succ_iff]
  constructor
  · rintro ⟨F, hF, hc⟩ hall
    apply (fail F).mpr _ (hall F hF.le)
    rw [← hF, ← card_product]
    refine card_le_card fun p hp => mem_filter.mpr ⟨hp, ?_⟩
    obtain ⟨hu, hv⟩ := mem_product.mp hp
    exact or_iff_not_imp_left.mpr (hc _ hu _ hv)
  · intro h
    obtain ⟨F, hf⟩ := not_forall.mp h
    obtain ⟨hk, hn⟩ := not_imp.mp hf
    have hl := (fail F).mp hn
    have hs : active R F ⊆ F ×ˢ F := filter_subset _ _
    have hu := card_le_card hs
    rw [card_product] at hu
    have he : F.card = k := by
      by_contra! hne
      have hlt : F.card < k := by omega
      exact (Nat.mul_self_lt_mul_self hlt).not_ge (hl.trans hu)
    have ha : active R F = F ×ˢ F := eq_of_subset_of_card_le hs (by
      rw [card_product, he]
      exact hl)
    refine ⟨F, he, fun u hu v hv huv => ?_⟩
    have hp : (u, v) ∈ active R F := ha.symm ▸ mem_product.mpr ⟨hu, hv⟩
    exact (mem_filter.mp hp).2.resolve_left huv

/-- A second encoding uses no outage at all. A directed rating from j
to i is one precisely on the diagonal and the ordered edges (i,j). -/
def graphCap (j i : J) : ℝ := if i = j ∨ R i j then 1 else 0

theorem graphCap_nonneg : 0 ≤ graphCap R := by
  intro j i
  change (0 : ℝ) ≤ graphCap R j i
  unfold graphCap
  split <;> norm_num

/-- Taking each need equal to its total inward rating makes the cut
intercept exactly the number of ordered edges inside it, including loops. -/
theorem internal_count [Fintype J] (S : Finset J) :
    gap (fun i => ∑ j, graphCap R j i) (graphCap R) 0 S =
      ((active R S).card : ℝ) := by
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, graphCap R j i := by
      simp only [gap, incoming, sub_zero]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have h := sum_sdiff (f := fun j => graphCap R j i) (subset_univ S)
      linarith only [h]
    _ = ∑ _p ∈ active R S, (1 : ℝ) := by
      simp only [active, sum_filter, sum_product, graphCap]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_one]

/-- Even with no events the optimum for one prescribed size detects
cliques. Searching the envelope need not compute this stronger output. -/
theorem prescribed_iff [Fintype J] (k : ℕ) :
    (∃ S : Finset J, S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → R u v) ↔
    ∃ S : Finset J, S.card = k ∧
      gap (fun i => ∑ j, graphCap R j i) (graphCap R) 0 S = (k : ℝ) ^ 2 := by
  refine exists_congr fun S => and_congr_right fun hk => ?_
  rw [internal_count, ← hk, sq, ← Nat.cast_mul, Nat.cast_inj, ← card_product]
  have hs : active R S ⊆ S ×ˢ S := filter_subset _ _
  constructor
  · intro hc
    have he : S ×ˢ S ⊆ active R S := by
      intro p hp
      obtain ⟨hu, hv⟩ := mem_product.mp hp
      exact mem_filter.mpr ⟨hp, or_iff_not_imp_left.mpr (hc _ hu _ hv)⟩
    exact congrArg Finset.card (eq_of_subset_of_card_le hs (card_le_card he))
  · intro hc u hu v hv huv
    have he := eq_of_subset_of_card_le hs hc.ge
    have hp : (u, v) ∈ active R S := by rw [he]; exact mem_product.mpr ⟨hu, hv⟩
    exact (mem_filter.mp hp).2.resolve_left huv

end PairEvents
end EnergyLib.Grid.Contingencies.Search
