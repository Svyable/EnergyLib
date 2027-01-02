-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Dependence.Coupling
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Prod.Lex.Basic

/-!
# The exact range of shortfall probability

An event is `Downward` if lower output from either source keeps it true. Its
largest mass over every joint law is the cheapest cut: all outcomes of the
first source below a level, plus the outcomes of the second source that fail
at that level. An explicit joint law attains it. The least mass follows from
the complement.

For a sum of two outputs this is the classical Makarov bound. The proof here
covers unequal masses, ties and zero masses.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Lower output from either source keeps the event true. -/
def Downward (w : ι → ℝ) (s : κ → ℝ) (A : ι → κ → Prop) : Prop :=
  ∀ i i' j j', w i' ≤ w i → s j' ≤ s j → A i j → A i' j'

/-- Mass of the first source below `w i`, plus mass of the second that fails at `i`. -/
def cut (a : ι → ℝ) (b : κ → ℝ) (w : ι → ℝ) (A : ι → κ → Prop) [∀ i j, Decidable (A i j)]
    (i : ι) : ℝ :=
  (∑ k, if w k < w i then a k else 0) + ∑ j, if A i j then b j else 0

/-- Cheapest cut, or one if every cut costs more. -/
def worst [Nonempty ι] (a : ι → ℝ) (b : κ → ℝ) (w : ι → ℝ) (A : ι → κ → Prop)
    [∀ i j, Decidable (A i j)] : ℝ :=
  min 1 (univ.inf' univ_nonempty (cut a b w A))

section Bounds

variable {a : ι → ℝ} {b : κ → ℝ} {w : ι → ℝ} {s : κ → ℝ} {A : ι → κ → Prop}
  [∀ i j, Decidable (A i j)]

/-- Every cut bounds every joint law. -/
theorem eventMass_le_cut {P : ι → κ → ℝ} (hP : Joint a b P) (hA : Downward w s A) (i : ι) :
    eventMass P A ≤ cut a b w A i := by
  have h1 : (∑ k, if w k < w i then a k else 0) = ∑ k, ∑ j, if w k < w i then P k j else 0 :=
    sum_congr rfl fun k _ => by split_ifs; exacts [(hP.row k).symm, sum_const_zero.symm]
  have h2 : (∑ j, if A i j then b j else 0) = ∑ k, ∑ j, if A i j then P k j else 0 := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by split_ifs; exacts [(hP.col j).symm, sum_const_zero.symm]
  rw [cut, h1, h2, ← sum_add_distrib]
  refine sum_le_sum fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  have h0 := hP.nonneg k j
  by_cases hk : A k j
  · by_cases hw : w k < w i
    · rw [ite_eq_left hk, ite_eq_left hw]; split_ifs <;> linarith
    · rw [ite_eq_left hk, ite_eq_left (hA k i j j (not_lt.1 hw) le_rfl hk), ite_eq_right hw,
        zero_add]
  · rw [ite_eq_right hk]; split_ifs <;> linarith

theorem eventMass_le_one {P : ι → κ → ℝ} (hP : Joint a b P) (ha : Masses a) :
    eventMass P A ≤ 1 := by
  rw [← hP.total ha]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
    split_ifs
    exacts [le_rfl, hP.nonneg i j]

/-- Order outcomes by output, with an arbitrary fixed order among ties. -/
@[reducible] def outputOrder (w : ι → ℝ) : LinearOrder ι :=
  LinearOrder.lift' (fun i => toLex (w i, Fintype.equivFin ι i)) fun i j h => by
    simpa using congrArg (fun x => (ofLex x).2) h

theorem outputOrder_le {i k : ι} (h : (outputOrder w).le i k) : w i ≤ w k := by
  have h' : toLex (w i, Fintype.equivFin ι i) ≤ toLex (w k, Fintype.equivFin ι k) := h
  rcases Prod.Lex.toLex_le_toLex.1 h' with h | h
  · exact h.le
  · exact h.1.le

theorem outputOrder_lt {i k : ι} (h : w i < w k) : (outputOrder w).lt i k :=
  Prod.Lex.toLex_lt_toLex.2 (.inl h)

variable [Nonempty ι]

theorem worst_nonneg (ha : Masses a) (hb : Masses b) : 0 ≤ worst a b w A :=
  le_min zero_le_one (le_inf' _ _ fun i _ => add_nonneg
    (sum_nonneg fun k _ => by split_ifs; exacts [ha.nonneg k, le_rfl])
    (sum_nonneg fun j _ => by split_ifs; exacts [hb.nonneg j, le_rfl]))

theorem worst_le_cut (i : ι) : worst a b w A ≤ cut a b w A i :=
  (min_le_right _ _).trans (inf'_le _ (mem_univ i))

theorem eventMass_le_worst {P : ι → κ → ℝ} (hP : Joint a b P) (ha : Masses a)
    (hA : Downward w s A) : eventMass P A ≤ worst a b w A :=
  le_min (eventMass_le_one hP ha) (le_inf' _ _ fun i _ => eventMass_le_cut hP hA i)

/-- **Sharp worst case.** The cheapest cut is the largest event mass over all
joint laws with the given marginals, and a joint law attains it. -/
theorem worst_isGreatest (ha : Masses a) (hb : Masses b) (hA : Downward w s A) :
    IsGreatest {m | ∃ P, Joint a b P ∧ eventMass P A = m} (worst a b w A) := by
  refine ⟨?_, fun _ ⟨P, hP, h⟩ => h ▸ eventMass_le_worst hP ha hA⟩
  let _ : LinearOrder ι := outputOrder w
  let _ : LinearOrder κ := outputOrder s
  have h0 := worst_nonneg (w := w) (A := A) ha hb
  have h1 : worst a b w A ≤ 1 := min_le_left _ _
  have hP := joint_twoBlock ha hb h0 h1
  refine ⟨_, hP, le_antisymm (eventMass_le_worst hP ha hA) ?_⟩
  refine le_eventMass_twoBlock ha hb
    (fun i j j' h hi => hA i i j j' le_rfl (outputOrder_le h) hi) h0 h1 fun i => ?_
  refine (worst_le_cut i).trans ?_
  unfold cut before
  gcongr
  rw [← sum_filter]
  refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ha.nonneg k
  simp only [mem_filter, mem_univ, true_and] at hk ⊢
  exact outputOrder_lt hk

/-- **Sharp best case**, from the worst case of the complement. -/
theorem best_isLeast (ha : Masses a) (hb : Masses b) (hA : Downward w s A) :
    IsLeast {m | ∃ P, Joint a b P ∧ eventMass P A = m}
      (1 - worst a b (-w) (fun i j => ¬ A i j)) := by
  have hn : Downward (-w) (-s) fun i j => ¬ A i j := fun i i' j j' h1 h2 h h' =>
    h (hA i' i j' j (neg_le_neg_iff.1 h1) (neg_le_neg_iff.1 h2) h')
  obtain ⟨⟨P, hP, h⟩, hle⟩ := worst_isGreatest ha hb hn
  refine ⟨⟨P, hP, ?_⟩, ?_⟩
  · rw [← h, eventMass_not hP ha]; ring
  · rintro _ ⟨Q, hQ, rfl⟩
    have := hle ⟨Q, hQ, rfl⟩
    rw [eventMass_not hQ ha] at this
    linarith

/-- **Exact certificate.** Every joint law keeps the event within `ε` exactly
when one cut does. -/
theorem robust_iff (ha : Masses a) (hb : Masses b) (hA : Downward w s A) {ε : ℝ} (hε : ε < 1) :
    (∀ P, Joint a b P → eventMass P A ≤ ε) ↔ ∃ i, cut a b w A i ≤ ε := by
  constructor
  · intro h
    obtain ⟨P, hP, hm⟩ := (worst_isGreatest ha hb hA).1
    have hw := hm ▸ h P hP
    obtain ⟨i, -, hi⟩ := exists_mem_eq_inf' (univ_nonempty (α := ι)) (cut a b w A)
    refine ⟨i, hi ▸ ?_⟩
    rcases min_le_iff.1 hw with h | h
    · exact absurd h (not_le.2 hε)
    · exact h
  · exact fun ⟨i, hi⟩ P hP => (eventMass_le_cut hP hA i).trans hi

/-! ### What an independence assumption can hide -/

/-- **Square-root law.** The cheapest cut squared is at most twice the mass
under independence. For a downward event the cheapest cut is the worst case. -/
theorem worst_sq_le (ha : Masses a) (hb : Masses b) :
    worst a b w A ^ 2 ≤ 2 * independentMass a b A := by
  let _ : LinearOrder ι := outputOrder w
  set M := worst a b w A with hM
  have h0 : 0 ≤ M := worst_nonneg ha hb
  have h1 : M ≤ 1 := min_le_left _ _
  have tel := telescope a fun x => -(max 0 (M - x)) ^ 2
  have e1 : max 0 (M - 1) = 0 := max_eq_left (by linarith)
  have e0 : max 0 (M - 0) = M := by rw [sub_zero]; exact max_eq_right h0
  rw [ha.total] at tel
  simp only [e1, e0] at tel
  have tel' : ∑ i, (-(max 0 (M - (before a i + a i))) ^ 2 - -(max 0 (M - before a i)) ^ 2) =
      M ^ 2 := by rw [tel]; ring
  rw [← tel', independentMass, eventMass, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hr : (∑ j, if A i j then a i * b j else 0) = a i * ∑ j, if A i j then b j else 0 := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by split_ifs <;> simp
  have hr0 : 0 ≤ ∑ j, if A i j then b j else 0 :=
    sum_nonneg fun j _ => by split_ifs; exacts [hb.nonneg j, le_rfl]
  have hc : M - before a i ≤ ∑ j, if A i j then b j else 0 := by
    have h := worst_le_cut (a := a) (b := b) (w := w) (A := A) i
    rw [← hM, cut] at h
    have : (∑ k, if w k < w i then a k else 0) ≤ before a i := by
      rw [← sum_filter, before]
      refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => ha.nonneg k
      simp only [mem_filter, mem_univ, true_and] at hk ⊢
      exact outputOrder_lt hk
    linarith
  have hai := ha.nonneg i
  rw [hr]
  have hx := max_le hr0 hc
  set x := max 0 (M - before a i) with hxd
  have hx0 : 0 ≤ x := le_max_left _ _
  have hy : x - a i ≤ max 0 (M - (before a i + a i)) := by
    rcases max_cases 0 (M - before a i) with h | h <;> rw [hxd, h.1]
    · linarith [le_max_left 0 (M - (before a i + a i))]
    · linarith [le_max_right 0 (M - (before a i + a i))]
  have hy0 : 0 ≤ max 0 (M - (before a i + a i)) := le_max_left _ _
  have hxr := mul_le_mul_of_nonneg_left hx hai
  rcases le_total x (a i) with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h hx0, sq_nonneg (max 0 (M - (before a i + a i)))]
  · nlinarith [pow_le_pow_left₀ (sub_nonneg.2 h) hy 2, sq_nonneg (a i)]

/-- **Design rule.** Meeting `ε ^ 2 / 2` under independence guarantees `ε` under
every joint law. -/
theorem robust_of_independent (ha : Masses a) (hb : Masses b) (hA : Downward w s A) {ε : ℝ}
    (hε : 0 ≤ ε) (h : independentMass a b A ≤ ε ^ 2 / 2) {P : ι → κ → ℝ} (hP : Joint a b P) :
    eventMass P A ≤ ε := by
  refine (eventMass_le_worst hP ha hA).trans ?_
  have := worst_sq_le (w := w) (A := A) ha hb
  exact le_of_sq_le_sq (by linarith) hε

/-- An independence assumption hides at most one half in absolute terms. -/
theorem hidden_le_half (ha : Masses a) (hb : Masses b) (hA : Downward w s A) {P : ι → κ → ℝ}
    (hP : Joint a b P) : eventMass P A - independentMass a b A ≤ 1 / 2 := by
  have h1 := worst_sq_le (w := w) (A := A) ha hb
  have h2 := eventMass_le_worst hP ha hA
  nlinarith [sq_nonneg (worst a b w A - 1)]

end Bounds

end EnergyLib.Reliability.Dependence
