-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Contingencies

/-!
# One outage panel for an entire shortage curve

With n vertices, retain a cut and one admissible event set for each size
1 through n. Their n affine inequalities and the empty cut decide every
common allowance and budget. The event sets alone suffice for redispatch
tests, even if a different flow is chosen at each allowance.

Effects add and the operator sees the entire contingency before dispatch.
All ratings after admissible damage must be nonnegative. Use kW in a single
interval or kWh on a time-expanded grid. See docs/research/outage-panel.md.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Contingencies

open Finset

variable {ι J : Type*} [Fintype ι] (d : ι → ℝ) (C : ι → ι → ℝ)
  (shock : J → ι → ℝ) (loss : J → ι → ι → ℝ)

/-- A dispatch chosen after seeing F stays within the aggregate excess budget L. -/
def Meets (F : Finset J) (b L : ℝ) : Prop :=
  ∃ f, Box (postC C loss F) f ∧ excess (postD d shock F) f b ≤ L

/-- The same admissible event sets suffice for every common allowance and budget.
The zero lower bound keeps the characterization valid even on an empty grid. -/
def ExactPanel (k : ℕ) (P : Finset (Finset J)) : Prop :=
  (∀ F ∈ P, F.card ≤ k) ∧ ∀ b L : ℝ,
    (∀ F : Finset J, F.card ≤ k → Meets d C shock loss F b L) ↔
    0 ≤ L ∧ ∀ F ∈ P, Meets d C shock loss F b L

variable [DecidableEq ι]

/-- All cuts of one size move at exactly the same rate with the allowance. -/
theorem gap_affine (b : ℝ) (S : Finset ι) :
    gap d C b S = gap d C 0 S - S.card * b := by
  simp only [gap, sub_zero, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- Row r represents cuts of size r + 1. Dominance is tested only at zero. -/
def Rows (k : ℕ) (A : Fin (Fintype.card ι) → Finset ι)
    (E : Fin (Fintype.card ι) → Finset J) : Prop :=
  ∀ r, (A r).card = r.val + 1 ∧ (E r).card ≤ k ∧
    ∀ (S : Finset ι) (F : Finset J), S.card = r.val + 1 → F.card ≤ k →
      gap (postD d shock F) (postC C loss F) 0 S ≤
        gap (postD d shock (E r)) (postC C loss (E r)) 0 (A r)

/-- First select adverse events by the existing exposure cutoff, then maximize
over cuts of the requested size. This never requires listing all event sets. -/
theorem exists_rows [Fintype J] (k : ℕ) :
    ∃ A E, Rows d C shock loss k A E := by
  classical
  have events (S : Finset ι) : ∃ F : Finset J, F.card ≤ k ∧
      ∀ G : Finset J, G.card ≤ k →
        gap (postD d shock G) (postC C loss G) 0 S ≤
          gap (postD d shock F) (postC C loss F) 0 S := by
    obtain ⟨F, _, h, _, _, hm⟩ := worst_cut_events d C shock loss k 0 S
    exact ⟨F, h.1, hm⟩
  choose bad hk hmax using events
  let score (S : Finset ι) := gap (postD d shock (bad S)) (postC C loss (bad S)) 0 S
  have best (r : Fin (Fintype.card ι)) : ∃ T : Finset ι, T.card = r.val + 1 ∧
      ∀ S : Finset ι, S.card = r.val + 1 → score S ≤ score T := by
    have hn : (powersetCard (r.val + 1) (univ : Finset ι)).Nonempty :=
      powersetCard_nonempty.mpr (by rw [card_univ]; exact r.isLt)
    obtain ⟨T, ht, hm⟩ := exists_max_image _ score hn
    exact ⟨T, (mem_powersetCard.mp ht).2, fun S hs =>
      hm S (mem_powersetCard.mpr ⟨subset_univ S, hs⟩)⟩
  choose A hsize hscore using best
  exact ⟨A, fun r => bad (A r), fun r => ⟨hsize r, hk _, fun S F hs hf =>
    (hmax S F hf).trans (hscore r S hs)⟩⟩

variable {d C shock loss} {k : ℕ}
  {A : Fin (Fintype.card ι) → Finset ι} {E : Fin (Fintype.card ι) → Finset J}

/-- The robust budget frontier is the upper envelope of the retained lines
and zero. The same rows apply at every real b, including ties. -/
theorem Rows.budget_iff (h : Rows d C shock loss k A E)
    (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F) (b L : ℝ) :
    (∀ F : Finset J, F.card ≤ k → Meets d C shock loss F b L) ↔
    0 ≤ L ∧ ∀ r, gap (postD d shock (E r)) (postC C loss (E r)) 0 (A r) -
      ((r.val : ℝ) + 1) * b ≤ L := by
  constructor
  · intro feasible
    obtain ⟨f, _, hf⟩ := feasible ∅ (by simp)
    refine ⟨(excess_nonneg _ f b).trans hf, fun r => ?_⟩
    obtain ⟨g, hg, he⟩ := feasible (E r) (h r).2.1
    have hu := (gap_le_excess _ hg b (A r)).trans he
    rw [gap_affine, (h r).1, Nat.cast_add, Nat.cast_one] at hu
    exact hu
  · rintro ⟨hz, lines⟩ F hF
    apply (EnergyLib.Grid.budget_iff _ _ (hC F hF) b L).mpr
    intro S
    rcases S.eq_empty_or_nonempty with h0 | h0
    · simpa [h0, gap, incoming] using hz
    have hp := card_pos.mpr h0
    have hu : S.card ≤ Fintype.card ι := card_le_univ S
    let r : Fin (Fintype.card ι) := ⟨S.card - 1, by omega⟩
    have hs : S.card = r.val + 1 := (Nat.sub_add_cancel hp).symm
    rw [gap_affine, hs, Nat.cast_add, Nat.cast_one]
    exact (sub_le_sub ((h r).2.2 S F hs hF) le_rfl).trans (lines r)

/-- How much uniform, fully deliverable reserve is required at each vertex?
Each retained cut asks for its remaining gap divided by its size. -/
def uniformReserve (d : ι → ℝ) (C : ι → ι → ℝ) (shock : J → ι → ℝ)
    (loss : J → ι → ι → ℝ) (A : Fin (Fintype.card ι) → Finset ι)
    (E : Fin (Fintype.card ι) → Finset J) (L : ℝ) : ℝ :=
  (insert 0 (univ.image fun r =>
    (gap (postD d shock (E r)) (postC C loss (E r)) 0 (A r) - L) /
      ((r.val : ℝ) + 1))).max' ⟨0, mem_insert_self _ _⟩

/-- The reserve computed from the rows is attained and least. The budget
must be nonnegative. No lower bound on the number of vertices is needed. -/
theorem Rows.least_uniformReserve (h : Rows d C shock loss k A E)
    (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F) {L : ℝ} (hL : 0 ≤ L) :
    IsLeast {b : ℝ | 0 ≤ b ∧ ∀ F : Finset J, F.card ≤ k → Meets d C shock loss F b L}
      (uniformReserve d C shock loss A E L) := by
  let required (r : Fin (Fintype.card ι)) :=
    (gap (postD d shock (E r)) (postC C loss (E r)) 0 (A r) - L) / ((r.val : ℝ) + 1)
  let rates : Finset ℝ := insert 0 (univ.image required)
  have hz : (0 : ℝ) ∈ rates := mem_insert_self _ _
  have hn : rates.Nonempty := ⟨0, hz⟩
  have line (b : ℝ) (r : Fin (Fintype.card ι)) : required r ≤ b ↔
      gap (postD d shock (E r)) (postC C loss (E r)) 0 (A r) - ((r.val : ℝ) + 1) * b ≤ L := by
    have hp : 0 < (r.val : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    unfold required
    rw [div_le_iff₀ hp, mul_comm b]
    constructor <;> intro hb <;> linarith only [hb]
  change IsLeast {b : ℝ | 0 ≤ b ∧ ∀ F : Finset J, F.card ≤ k → Meets d C shock loss F b L}
    (rates.max' hn)
  constructor
  · refine ⟨rates.le_max' 0 hz, (h.budget_iff hC (rates.max' hn) L).mpr ⟨hL, fun r => ?_⟩⟩
    exact (line (rates.max' hn) r).mp (rates.le_max' (required r)
      (mem_insert_of_mem (mem_image_of_mem required (mem_univ r))))
  · intro b hb
    have bound := ((h.budget_iff hC b L).mp hb.2).2
    apply rates.max'_le hn b
    intro y hy
    rcases mem_insert.mp hy with hzero | hpos
    · exact hzero.le.trans hb.1
    · obtain ⟨r, _, rfl⟩ := mem_image.mp hpos
      exact (line b r).mpr (bound r)

/-- Deduplicating the event sets preserves the whole redispatch test. -/
theorem Rows.exactPanel [DecidableEq J] (h : Rows d C shock loss k A E)
    (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F) :
    ExactPanel d C shock loss k (univ.image E) := by
  have valid : ∀ F ∈ univ.image E, F.card ≤ k := by
    intro F hF
    obtain ⟨r, _, rfl⟩ := mem_image.mp hF
    exact (h r).2.1
  refine ⟨valid, fun b L => ⟨fun feasible => ⟨((h.budget_iff hC b L).mp feasible).1,
    fun F hF => feasible F (valid F hF)⟩, ?_⟩⟩
  rintro ⟨hz, test⟩
  refine (h.budget_iff hC b L).mpr ⟨hz, fun r => ?_⟩
  obtain ⟨f, hf, he⟩ := test (E r) (mem_image_of_mem E (mem_univ r))
  have hu := (gap_le_excess _ hf b (A r)).trans he
  rw [gap_affine, (h r).1, Nat.cast_add, Nat.cast_one] at hu
  exact hu

/-- At most n actual contingencies suffice simultaneously for all budgets and
allowances on a fixed n-vertex network, independently of the number of events. -/
theorem exists_exactPanel [Fintype J] (d : ι → ℝ) (C : ι → ι → ℝ)
    (shock : J → ι → ℝ) (loss : J → ι → ι → ℝ) (k : ℕ)
    (hC : ∀ F : Finset J, F.card ≤ k → 0 ≤ postC C loss F) :
    ∃ P : Finset (Finset J), P.card ≤ Fintype.card ι ∧ ExactPanel d C shock loss k P := by
  classical
  obtain ⟨A, E, h⟩ := exists_rows d C shock loss k
  refine ⟨univ.image E, card_image_le.trans ?_, h.exactPanel hC⟩
  simp

end EnergyLib.Grid.Contingencies
