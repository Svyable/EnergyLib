-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSizing
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Eliminating nonnegative investment and dispatch decisions

A row requires d ≤ k K + a · x. Only the budget slope k must be nonnegative.
Fourier–Motzkin elimination retains nonpositive rows at zero and pairs
each lower bound with each upper bound. Zero rows pad a fixed index type.
This is a specification for small exact problems, with no efficiency claim.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Planning

open EnergyLib.Storage

variable {V I : Type} [Fintype I] [Nonempty I]

structure Row (V : Type) where
  a : V → ℝ
  k : ℝ
  d : ℝ

def Row.value (r : Row V) (s : Finset V) (x : V → ℝ) (K : ℝ) : ℝ :=
  r.k * K + (∑ v ∈ s, r.a v * x v) - r.d

def Holds (s : Finset V) (r : I → Row V) (K : ℝ) : Prop :=
  ∃ x : V → ℝ, (∀ v, 0 ≤ x v) ∧ ∀ i, 0 ≤ (r i).value s x K

def mix (r t : Row V) (p q : ℝ) : Row V :=
  ⟨fun w => p * r.a w + q * t.a w, p * r.k + q * t.k, p * r.d + q * t.d⟩

def shrink (v : V) (r : I → Row V) : I ⊕ (I × I) → Row V
  | .inl i => if (r i).a v ≤ 0 then r i else ⟨fun _ => 0, 0, 0⟩
  | .inr (i,j) =>
    if 0 < (r i).a v ∧ (r j).a v < 0 then
      mix (r i) (r j) (-(r j).a v) ((r i).a v)
    else ⟨fun _ => 0, 0, 0⟩

theorem mix_value (r t : Row V) (p q : ℝ) (s : Finset V) (x : V → ℝ) (K : ℝ) :
    (mix r t p q).value s x K = p * r.value s x K + q * t.value s x K := by
  simp only [Row.value, mix, add_mul, Finset.sum_add_distrib, mul_assoc,
    ← Finset.mul_sum]
  ring

theorem shrink_step (s : Finset V) (v : V) (r : I → Row V) (x : V → ℝ) (K : ℝ) :
    (∃ z : ℝ, 0 ≤ z ∧ ∀ i, 0 ≤ (r i).a v * z + (r i).value s x K) ↔
      ∀ j, 0 ≤ (shrink v r j).value s x K := by
  constructor
  · rintro ⟨z, hz, h⟩ (i | ⟨i,j⟩)
    · simp only [shrink]
      split
      next hi => linarith only [h i, mul_nonpos_of_nonpos_of_nonneg hi hz]
      next => simp [Row.value]
    · simp only [shrink]
      split
      next hij =>
        rw [mix_value]
        linarith only [mul_nonneg (neg_nonneg.mpr hij.2.le) (h i),
          mul_nonneg hij.1.le (h j)]
      next => simp [Row.value]
  · intro h
    let a := fun i => (r i).a v
    let b := fun i => (r i).value s x K
    let z := scaleFloor a (fun i => -b i)
    have hz := (scaleFloor_le_iff a (fun i => -b i) z).mp le_rfl
    refine ⟨z, hz.1, fun j => ?_⟩
    change 0 ≤ a j * z + b j
    rcases lt_or_ge 0 (a j) with hj | hj
    · linarith only [(div_le_iff₀ hj).mp (hz.2 j hj)]
    have hb : 0 ≤ b j := by
      have e := h (.inl j)
      rw [shrink, ite_eq_left hj] at e
      exact e
    rcases hj.eq_or_lt with he | hn
    · simpa [he] using hb
    have hu : z ≤ b j / (-a j) := by
      refine (scaleFloor_le_iff a (fun i => -b i) _).mpr
        ⟨div_nonneg hb (neg_nonneg.mpr hj), fun i hi => ?_⟩
      have e := h (.inr (i,j))
      rw [shrink, ite_eq_left ⟨hi, hn⟩, mix_value] at e
      change 0 ≤ -a j * b i + a i * b j at e
      rw [div_le_div_iff₀ hi (neg_pos.mpr hn)]
      linarith only [e]
    linarith only [(le_div_iff₀ (neg_pos.mpr hn)).mp hu]

variable [DecidableEq V]

theorem shrink_iff (s : Finset V) (v : V) (hv : v ∉ s) (r : I → Row V) (K : ℝ) :
    Holds (insert v s) r K ↔ Holds s (shrink v r) K := by
  constructor
  · rintro ⟨x,hx,h⟩
    refine ⟨x,hx,(shrink_step s v r x K).mp ⟨x v,hx v,fun i => ?_⟩⟩
    have e := h i
    unfold Row.value at e ⊢
    rw [Finset.sum_insert hv] at e
    linarith only [e]
  · rintro ⟨x,hx,h⟩
    obtain ⟨z,hz,hh⟩ := (shrink_step s v r x K).mpr h
    refine ⟨Function.update x v z, fun w => ?_, fun i => ?_⟩
    · by_cases hw : w = v
      · simpa [hw] using hz
      · simpa [hw] using hx w
    · have e := hh i
      have same : (∑ w ∈ s, (r i).a w * Function.update x v z w) =
          ∑ w ∈ s, (r i).a w * x w := by
        refine Finset.sum_congr rfl fun w hw => ?_
        rw [Function.update_of_ne (show w ≠ v from fun he => hv (he ▸ hw))]
      unfold Row.value at e ⊢
      rw [Finset.sum_insert hv, Function.update_self, same]
      linarith only [e]

/-- None detects an impossible constant row. Otherwise the result is the
least nonnegative budget, including when the feasible set is unbounded. -/
def quoteCost (vs : List V) {J : Type} [Fintype J] [Nonempty J]
    (r : J → Row V) : Option ℝ :=
  match vs with
  | [] => if ∀ i, (r i).k = 0 → (r i).d ≤ 0 then
      some (scaleFloor (fun i => (r i).k) (fun i => (r i).d)) else none
  | v :: ws => quoteCost ws (shrink v r)
termination_by structural vs

theorem quoteCost_iff (vs : List V) (hn : vs.Nodup) (r : I → Row V)
    (hk : ∀ i, 0 ≤ (r i).k) (K : ℝ) :
    (∃ m, quoteCost vs r = some m ∧ m ≤ K) ↔ 0 ≤ K ∧ Holds vs.toFinset r K := by
  induction vs generalizing I with
  | nil =>
    rw [quoteCost]
    simp only [List.toFinset_nil, Holds, Row.value, Finset.sum_empty, add_zero, sub_nonneg]
    split
    next he =>
      let a := fun i => (r i).k
      let b := fun i => (r i).d
      constructor
      · rintro ⟨m,hm,hle⟩
        have eq : scaleFloor a b = m := Option.some.inj hm
        obtain ⟨hK,h⟩ := (scaleFloor_le_iff a b K).mp (eq.trans_le hle)
        refine ⟨hK,fun _ => 0,fun _ => le_rfl,fun i => ?_⟩
        rcases (hk i).eq_or_lt with hi | hi
        · simpa [← hi] using he i hi.symm
        · rw [mul_comm]
          exact (div_le_iff₀ hi).mp (h i hi)
      · rintro ⟨hK,x,_,h⟩
        refine ⟨scaleFloor a b,rfl,(scaleFloor_le_iff a b K).mpr ⟨hK,fun i hi => ?_⟩⟩
        rw [div_le_iff₀ hi, mul_comm]
        exact h i
    next he =>
      constructor
      · rintro ⟨m,hm,_⟩
        cases hm
      · rintro ⟨_,x,_,h⟩
        exact (he (fun i hi => by simpa [hi] using h i)).elim
  | cons v vs ih =>
    rw [List.nodup_cons] at hn
    rw [quoteCost, List.toFinset_cons, shrink_iff _ _ (by simpa using hn.1)]
    apply ih hn.2
    rintro (i | ⟨i,j⟩)
    · simp only [shrink]
      split
      · exact hk i
      · exact le_rfl
    · simp only [shrink]
      split
      next hij =>
        exact add_nonneg (mul_nonneg (neg_nonneg.mpr hij.2.le) (hk i))
          (mul_nonneg hij.1.le (hk j))
      next => exact le_rfl

end EnergyLib.Planning
end
