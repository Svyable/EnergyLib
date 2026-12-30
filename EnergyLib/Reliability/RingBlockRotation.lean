-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Reliability.RingBlockBounds
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Uniform cyclic rotation realizes count laws as identical block marginals -/
@[expose] public noncomputable section
open scoped BigOperators
namespace EnergyLib.RingBlockBounds

/-- Three disjoint states of an abstract block. -/
inductive BlockState | C | S | D deriving DecidableEq

variable {n : ℕ} [NeZero n] {Ω : Type*} [Fintype Ω]

/-- Finite joint law on abstract ring block states. -/
structure JointLaw (n : ℕ) (Ω : Type*) [NeZero n] [Fintype Ω] where
  weight : Ω → ℝ
  block : Ω → ZMod n → BlockState
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1

namespace JointLaw

/-- Count the occurrences of one label in a configuration. -/
def count (J : JointLaw n Ω) (ω : Ω) (b : BlockState) : ℕ :=
  ∑ i, if J.block ω i = b then 1 else 0

/-- Forget configuration detail but preserve nonnegative count law and its failure event. -/
def counts (J : JointLaw n Ω) : CountLaw n Ω where
  weight := J.weight
  S := fun ω => J.count ω .S
  D := fun ω => J.count ω .D
  nonneg := J.nonneg
  total := J.total
  bounded ω := by
    rw [count, count, ← Finset.sum_add_distrib]
    calc
      _ ≤ ∑ _ : ZMod n, (1:ℕ) := Finset.sum_le_sum fun i _ => by
        cases J.block ω i <;> decide
      _ = n := by simp [ZMod.card]

/-- Marginal mass of one label at one block. -/
def marginal (J : JointLaw n Ω) (i : ZMod n) (b : BlockState) : ℝ :=
  ∑ ω, J.weight ω * (if J.block ω i = b then 1 else 0)

/-- The sum of marginal probabilities equals the count expectation. -/
theorem expect_count (J : JointLaw n Ω) (b : BlockState) :
    J.counts.expect (fun ω => J.count ω b) = ∑ i, J.marginal i b := by
  unfold CountLaw.expect marginal count
  simp only [counts, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]

/-- The first moments follow from actual identical block marginals. -/
theorem moments (J : JointLaw n Ω) (s d : ℝ)
    (hs : ∀ i, J.marginal i .S = s) (hd : ∀ i, J.marginal i .D = d) :
    J.counts.Moments s d := by
  constructor
  · change J.counts.expect (fun ω => J.count ω .S) = _
    rw [expect_count]
    simp [hs, ZMod.card, nsmul_eq_mul]
  · change J.counts.expect (fun ω => J.count ω .D) = _
    rw [expect_count]
    simp [hd, ZMod.card, nsmul_eq_mul]

/-- Universal joint-law bounds without the converse assumption of independence. -/
theorem bounds (J : JointLaw n Ω) (hn : 3 ≤ n) (s d : ℝ)
    (hs : ∀ i, J.marginal i .S = s) (hd : ∀ i, J.marginal i .D = d) :
    max (max d (((n:ℝ)*(s+d)-1)/((n:ℝ)-1))) 0 ≤ J.counts.failure ∧
      J.counts.failure ≤ min 1 ((n:ℝ)*(d+s/2)) :=
  CountLaw.bounds J.counts hn (J.moments s d hs hd)

end JointLaw

/-- Exactly x indices in a prefix of length x. -/
theorem sum_prefix (m x : ℕ) (hx : x ≤ m) :
    (∑ i : Fin m, if i.val < x then (1:ℕ) else 0) = x := by
  induction m with
  | zero =>
    have hx0 : x = 0 := by omega
    subst x
    simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases h : x ≤ m
    · have he : ¬m < x := by omega
      simp only [Fin.val_castSucc, Fin.val_last, ite_eq_right he, add_zero]
      exact ih h
    · have he : x = m+1 := by omega
      subst x
      have hp (i : Fin m) : i.val < m+1 := by omega
      simp [hp]

theorem zmod_prefix (x : ℕ) (hx : x ≤ n) :
    (∑ i : ZMod n, if i.val < x then (1:ℕ) else 0) = x := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m => exact sum_prefix (m+1) x hx

/-- One arrangement with x S positions followed by y D positions. -/
def baseState (x y : ℕ) (i : ZMod n) : BlockState :=
  if i.val < x then .S else if i.val < x+y then .D else .C

theorem base_count_S (x y : ℕ) (h : x+y ≤ n) :
    (∑ i : ZMod n, if baseState x y i = .S then (1:ℕ) else 0) = x := by
  calc
    _ = ∑ i : ZMod n, if i.val < x then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hsmall : i.val < x
      · simp [baseState, hsmall]
      · by_cases hwide : i.val < x+y <;> simp [baseState, hsmall, hwide]
    _ = x := zmod_prefix x (by omega)

theorem base_count_D (x y : ℕ) (h : x+y ≤ n) :
    (∑ i : ZMod n, if baseState x y i = .D then (1:ℕ) else 0) = y := by
  have he :
      (∑ i : ZMod n, if baseState x y i = .S then (1:ℕ) else 0) +
      (∑ i : ZMod n, if baseState x y i = .D then (1:ℕ) else 0) =
      ∑ i : ZMod n, if i.val < x+y then (1:ℕ) else 0 := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hsmall : i.val < x
    · have hwide : i.val < x+y := by omega
      simp [baseState, hsmall, hwide]
    · by_cases hwide : i.val < x+y <;> simp [baseState, hsmall, hwide]
  rw [base_count_S x y h, zmod_prefix (x+y) h] at he
  omega

/-- Each configuration rotates through every site once. -/
def rotate (i : ZMod n) : ZMod n ≃ ZMod n where
  toFun := fun j => j+i
  invFun := fun j => j-i
  left_inv j := by simp
  right_inv j := by simp

theorem sum_rotate {M : Type*} [AddCommMonoid M] (f : ZMod n → M) (i : ZMod n) :
    (∑ j, f (j+i)) = ∑ j, f j :=
  Fintype.sum_equiv (rotate i) _ _ (fun _ => rfl)

/-- Uniformly rotate any count-law realization, preserving scenario weights. -/
def lift (L : CountLaw n Ω) : JointLaw n (Ω × ZMod n) where
  weight := fun a => L.weight a.1 / n
  block := fun a i => baseState (L.S a.1) (L.D a.1) (i+a.2)
  nonneg a := div_nonneg (L.nonneg a.1) (Nat.cast_nonneg _)
  total := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    calc
      _ = ∑ ω, L.weight ω := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [mul_comm, div_mul_cancel₀ _ hn]
      _ = 1 := L.total

/-- Rotation does not change either count. -/
theorem lift_counts (L : CountLaw n Ω) (ω : Ω × ZMod n) :
    (lift L).count ω .S = L.S ω.1 ∧ (lift L).count ω .D = L.D ω.1 := by
  constructor
  · change (∑ i : ZMod n, if baseState (L.S ω.1) (L.D ω.1) (i+ω.2) = .S
        then (1:ℕ) else 0) = _
    rw [sum_rotate (fun j => if baseState (L.S ω.1) (L.D ω.1) j = .S then (1:ℕ) else 0) ω.2]
    exact base_count_S _ _ (L.bounded _)
  · change (∑ i : ZMod n, if baseState (L.S ω.1) (L.D ω.1) (i+ω.2) = .D
        then (1:ℕ) else 0) = _
    rw [sum_rotate (fun j => if baseState (L.S ω.1) (L.D ω.1) j = .D then (1:ℕ) else 0) ω.2]
    exact base_count_D _ _ (L.bounded _)

/-- Both marginals are exact at every site, not merely their average. -/
theorem lift_marginals (L : CountLaw n Ω) {s d : ℝ} (hm : L.Moments s d) :
    (∀ i, (lift L).marginal i .S = s) ∧
    (∀ i, (lift L).marginal i .D = d) := by
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h (i : ZMod n) (b : BlockState) (f : Ω → ℕ)
      (hf : ∀ ω, (∑ j : ZMod n, if baseState (L.S ω) (L.D ω) j = b
        then (1:ℕ) else 0) = f ω) :
      (lift L).marginal i b = L.expect (fun ω => f ω) / n := by
    unfold JointLaw.marginal
    rw [Fintype.sum_prod_type]
    change (∑ ω : Ω, ∑ j : ZMod n, L.weight ω / (n:ℝ) *
      (if baseState (L.S ω) (L.D ω) (i+j) = b then 1 else 0)) =
      L.expect (fun ω => f ω) / n
    have hstep (ω : Ω) :
        (∑ j : ZMod n, if baseState (L.S ω) (L.D ω) (i+j) = b then (1:ℝ) else 0) =
          (f ω:ℝ) := by
      have hnat := hf ω
      have hcast : (↑(∑ j : ZMod n, if baseState (L.S ω) (L.D ω) j = b then (1:ℕ) else 0):ℝ) = (f ω:ℝ) :=
        congrArg (fun v : ℕ => (v:ℝ)) hnat
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at hcast
      simp_rw [add_comm i]
      rw [sum_rotate (fun j => if baseState (L.S ω) (L.D ω) j = b then (1:ℝ) else 0) i]
      exact hcast
    calc
      _ = ∑ ω, L.weight ω / (n:ℝ) * (f ω:ℝ) := by
        apply Finset.sum_congr rfl
        intro ω _
        rw [← Finset.mul_sum, hstep]
      _ = _ := by
        unfold CountLaw.expect
        simp only [div_eq_mul_inv, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro ω _
        ring
  constructor
  · intro i
    rw [h i .S L.S (fun ω => base_count_S _ _ (L.bounded _)), hm.1, mul_comm, mul_div_cancel_right₀ _ hn]
  · intro i
    rw [h i .D L.D (fun ω => base_count_D _ _ (L.bounded _)), hm.2, mul_comm, mul_div_cancel_right₀ _ hn]

/-- Uniform rotation preserves abstract failure probability exactly. -/
theorem lift_failure (L : CountLaw n Ω) :
    (lift L).counts.failure = L.failure := by
  unfold CountLaw.failure CountLaw.expect
  rw [Fintype.sum_prod_type]
  have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h (ω : Ω) (j : ZMod n) :
      (lift L).counts.indicator (ω,j) = L.indicator ω := by
    unfold CountLaw.indicator
    change (if 0 < (lift L).count (ω,j) .D ∨ 2 ≤ (lift L).count (ω,j) .S then 1 else 0) = _
    rw [(lift_counts L (ω,j)).1, (lift_counts L (ω,j)).2]
  simp_rw [h]
  simp only [JointLaw.counts, lift, Finset.sum_const, Finset.card_univ, ZMod.card,
    nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro ω _
  have he := div_mul_cancel₀ (L.weight ω) hn
  rw [← mul_assoc, mul_comm (n:ℝ), he]

/-- The lower endpoint is attained by a genuine joint law of block states. -/
theorem joint_lower_attained (hn : 3 ≤ n) {s d : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) :
    ∃ J : JointLaw n (Fin 3 × ZMod n),
      (∀ i, J.marginal i .S = s) ∧ (∀ i, J.marginal i .D = d) ∧
      J.counts.failure = max (max d (((n:ℝ)*(s+d)-1)/((n:ℝ)-1))) 0 := by
  obtain ⟨L,hm,hf⟩ := lower_attained n hn hs hd ht
  exact ⟨lift L, (lift_marginals L hm).1, (lift_marginals L hm).2, (lift_failure L).trans hf⟩

/-- The upper endpoint is attained by a genuine joint law of block states. -/
theorem joint_upper_attained (hn : 3 ≤ n) {s d : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) :
    ∃ J : JointLaw n (Fin 3 × ZMod n),
      (∀ i, J.marginal i .S = s) ∧ (∀ i, J.marginal i .D = d) ∧
      J.counts.failure = min 1 ((n:ℝ)*(d+s/2)) := by
  obtain ⟨L,hm,hf⟩ := upper_attained n hn hs hd ht
  exact ⟨lift L, (lift_marginals L hm).1, (lift_marginals L hm).2, (lift_failure L).trans hf⟩

end EnergyLib.RingBlockBounds
