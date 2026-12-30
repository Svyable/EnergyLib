-- SPDX-License-Identifier: 0BSD
module
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sharp count-law bounds for arbitrarily correlated abstract ring blocks

Motivated by Pjotr Buys's independent ring-block reliability mechanism
(https://github.com/Pjotr5/ReliabilityRoots/tree/494bca0856e200a8698687a11067931a6aed230b,
`cycleSubst_reliabilityFun`). This is an independent proof of a finite abstract
count model; no donor source is copied or imported. C means intact, S means
single interruption, D means disconnection; the abstract failure event is a
D or two S. No graph, flow, physical grid equivalence or independence is assumed.
-/

@[expose] public noncomputable section
open scoped BigOperators
namespace EnergyLib.RingBlockBounds

/-- Finite law of disjoint S and D counts, with arbitrary dependence. -/
structure CountLaw (n : ℕ) (Ω : Type*) [Fintype Ω] where
  weight : Ω → ℝ
  S : Ω → ℕ
  D : Ω → ℕ
  nonneg : ∀ ω, 0 ≤ weight ω
  total : ∑ ω, weight ω = 1
  bounded : ∀ ω, S ω + D ω ≤ n

namespace CountLaw
variable {n : ℕ} {Ω : Type*} [Fintype Ω]

/-- Weighted expectation in a finite law. -/
def expect (L : CountLaw n Ω) (f : Ω → ℝ) : ℝ :=
  ∑ ω, L.weight ω * f ω

theorem expect_const (L : CountLaw n Ω) (b : ℝ) :
    L.expect (fun _ => b) = b := by
  rw [expect, ← Finset.sum_mul, L.total, one_mul]

theorem expect_add (L : CountLaw n Ω) (f g : Ω → ℝ) :
    L.expect (fun ω => f ω + g ω) = L.expect f + L.expect g := by
  simp only [expect, mul_add, Finset.sum_add_distrib]

theorem expect_scale (L : CountLaw n Ω) (b : ℝ) (f : Ω → ℝ) :
    L.expect (fun ω => b * f ω) = b * L.expect f := by
  unfold expect
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ω _
  ring

theorem expect_mono (L : CountLaw n Ω) (f g : Ω → ℝ)
    (h : ∀ ω, f ω ≤ g ω) : L.expect f ≤ L.expect g :=
  Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (h ω) (L.nonneg ω)

/-- Failure means at least one D or at least two S. -/
def indicator (L : CountLaw n Ω) (ω : Ω) : ℝ :=
  if 0 < L.D ω ∨ 2 ≤ L.S ω then 1 else 0

/-- Probability mass of abstract failure. -/
def failure (L : CountLaw n Ω) : ℝ := L.expect L.indicator

/-- Identical block marginals entail precisely these first moments. -/
def Moments (L : CountLaw n Ω) (s d : ℝ) : Prop :=
  L.expect (fun ω => L.S ω) = (n:ℝ)*s ∧
    L.expect (fun ω => L.D ω) = (n:ℝ)*d

/-- Lower bound from the D count, and lower bound from S+D excess.
Upper bound charges one D or half an S. -/
theorem bounds (L : CountLaw n Ω) (hn : 3 ≤ n) {s d : ℝ}
    (hm : L.Moments s d) :
    max (max d (((n:ℝ)*(s+d)-1)/((n:ℝ)-1))) 0 ≤ L.failure ∧
      L.failure ≤ min 1 ((n:ℝ)*(d+s/2)) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hD : ∀ ω, (L.D ω:ℝ) ≤ (n:ℝ)*L.indicator ω := by
    intro ω
    have hy := L.bounded ω
    unfold indicator
    split_ifs with hf
    · simp only [mul_one]
      exact_mod_cast (show L.D ω ≤ n by omega)
    · have hz : L.D ω = 0 := by omega
      simp [hz]
  have hAll : ∀ ω, (L.S ω:ℝ)+(L.D ω:ℝ) ≤
      1+((n:ℝ)-1)*L.indicator ω := by
    intro ω
    have hy : ((L.S ω:ℝ)+(L.D ω:ℝ)) ≤ n := by exact_mod_cast L.bounded ω
    unfold indicator
    split_ifs with hf
    · linarith
    · have hz : L.S ω + L.D ω ≤ 1 := by omega
      have hz' : (L.S ω:ℝ)+(L.D ω:ℝ) ≤ 1 := by exact_mod_cast hz
      linarith
  have hUp : ∀ ω, L.indicator ω ≤ (L.D ω:ℝ)+(L.S ω:ℝ)/2 := by
    intro ω
    unfold indicator
    split_ifs with hf
    · rcases hf with hy | hx
      · have h : (1:ℝ) ≤ L.D ω := by exact_mod_cast hy
        have hs : (0:ℝ) ≤ L.S ω := by positivity
        linarith
      · have h : (2:ℝ) ≤ L.S ω := by exact_mod_cast hx
        have hd' : (0:ℝ) ≤ L.D ω := by positivity
        linarith
    · positivity
  have h0 : 0 ≤ L.failure := by
    have hh := L.expect_mono (fun _ => 0) L.indicator (fun ω => by
      unfold indicator
      split_ifs <;> norm_num)
    rwa [expect_const] at hh
  have h1 : L.failure ≤ 1 := by
    have hh := L.expect_mono L.indicator (fun _ => 1) (fun ω => by
      unfold indicator
      split_ifs <;> norm_num)
    rwa [expect_const] at hh
  have hdl := L.expect_mono _ _ hD
  rw [expect_scale, hm.2] at hdl
  have hdL : d ≤ L.failure := by
    apply le_of_mul_le_mul_left hdl
    linarith
  have hall := L.expect_mono _ _ hAll
  rw [expect_add, expect_add, expect_const, expect_scale, hm.1, hm.2] at hall
  have hpL : ((n:ℝ)*(s+d)-1)/((n:ℝ)-1) ≤ L.failure := by
    apply (div_le_iff₀ (by linarith : 0 < (n:ℝ)-1)).mpr
    change (n:ℝ)*s + (n:ℝ)*d ≤ 1+((n:ℝ)-1)*L.failure at hall
    linarith
  have hup := L.expect_mono _ _ hUp
  have hand : L.expect (fun ω => (L.S ω:ℝ)/2) = (1/2:ℝ)*L.expect (fun ω => L.S ω) := by
    rw [← expect_scale]
    congr 1
    funext ω
    ring
  rw [expect_add, hand, hm.1, hm.2] at hup
  exact ⟨max_le (max_le hdL hpL) h0, le_min h1 (by
    change L.failure ≤ (n:ℝ)*d + (1/2:ℝ)*((n:ℝ)*s) at hup
    linarith)⟩

end CountLaw

/-- Three count atoms suffice for both endpoint constructions. -/
def vec3 {α : Type*} (a b c : α) : Fin 3 → α :=
  Fin.cases a (Fin.cases b (fun _ => c))

@[simp] theorem vec3_zero {α : Type*} (a b c : α) : vec3 a b c 0 = a := rfl
@[simp] theorem vec3_one {α : Type*} (a b c : α) : vec3 a b c 1 = b := rfl
@[simp] theorem vec3_two {α : Type*} (a b c : α) : vec3 a b c 2 = c := rfl

/-- Construct a normalized three-atom law from valid nonnegative data. -/
def law3 (n : ℕ) (a b c : ℝ) (x₀ x₁ x₂ y₀ y₁ y₂ : ℕ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hw : a+b+c=1)
    (h₀ : x₀+y₀≤n) (h₁ : x₁+y₁≤n) (h₂ : x₂+y₂≤n) : CountLaw n (Fin 3) where
  weight := vec3 a b c
  S := vec3 x₀ x₁ x₂
  D := vec3 y₀ y₁ y₂
  nonneg i := by fin_cases i <;> simpa
  total := by simpa [Fin.sum_univ_three] using hw
  bounded i := by fin_cases i <;> simpa

/-- Explicit sharp lower endpoint for count laws. -/
theorem lower_attained (n : ℕ) (hn : 3 ≤ n) {s d : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) :
    ∃ L : CountLaw n (Fin 3), L.Moments s d ∧
      L.failure = max (max d (((n:ℝ)*(s+d)-1)/((n:ℝ)-1))) 0 := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : 0 < (n:ℝ)-1 := by linarith
  let p := ((n:ℝ)*(s+d)-1)/((n:ℝ)-1)
  have hp_eq : p*((n:ℝ)-1) = (n:ℝ)*(s+d)-1 :=
    (div_mul_cancel₀ _ hn1.ne')
  have hp1 : p ≤ 1 := by
    apply (div_le_iff₀ hn1).mpr
    have hmul := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ n by positivity)
    linarith
  by_cases h : p ≤ d
  · have hrem : 0 ≤ 1-d-(n:ℝ)*s := by
      have hmul := mul_le_mul_of_nonneg_right h hn1.le
      linarith
    let L := law3 n d ((n:ℝ)*s) (1-d-(n:ℝ)*s)
      0 1 0 n 0 0 hd (by positivity) hrem (by ring) (by omega) (by omega) (by omega)
    refine ⟨L, ⟨?_,?_⟩, ?_⟩
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
      ring
    · change L.failure = max (max d p) 0
      rw [max_eq_left h, max_eq_left hd]
      simp [CountLaw.failure, CountLaw.expect, CountLaw.indicator, law3, L,
        Fin.sum_univ_three, show 0<n by omega]
  · have hdp : d ≤ p := le_of_lt (lt_of_not_ge h)
    let L := law3 n d (p-d) (1-p) 0 n 1 n 0 0
      hd (sub_nonneg.mpr hdp) (sub_nonneg.mpr hp1) (by ring)
      (by omega) (by omega) (by omega)
    refine ⟨L, ⟨?_,?_⟩, ?_⟩
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
      linarith
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
      ring
    · change L.failure = max (max d p) 0
      rw [max_eq_right hdp, max_eq_left (hd.trans hdp)]
      simp [CountLaw.failure, CountLaw.expect, CountLaw.indicator, law3, L,
        Fin.sum_univ_three, show 0<n by omega, show 2≤n by omega]

/-- Explicit sharp upper endpoint for count laws. -/
theorem upper_attained (n : ℕ) (hn : 3 ≤ n) {s d : ℝ}
    (hs : 0 ≤ s) (hd : 0 ≤ d) (ht : s+d ≤ 1) :
    ∃ L : CountLaw n (Fin 3), L.Moments s d ∧
      L.failure = min 1 ((n:ℝ)*(d+s/2)) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  by_cases hu : (n:ℝ)*(d+s/2) ≤ 1
  · have hrem : 0 ≤ 1-(n:ℝ)*d-(n:ℝ)*s/2 := by linarith
    let L := law3 n (1-(n:ℝ)*d-(n:ℝ)*s/2) ((n:ℝ)*d) ((n:ℝ)*s/2)
      0 0 2 0 1 0 hrem (by positivity) (by positivity) (by ring)
      (by omega) (by omega) (by omega)
    refine ⟨L, ⟨?_,?_⟩, ?_⟩
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
    · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
    · rw [min_eq_right hu]
      simp [CountLaw.failure, CountLaw.expect, CountLaw.indicator, law3, L, Fin.sum_univ_three]
      ring
  · have huv : 1 ≤ (n:ℝ)*(d+s/2) := le_of_lt (lt_of_not_ge hu)
    by_cases h : 1 ≤ (n:ℝ)*d+s
    · let b := ((n:ℝ)*d+s-1)/((n:ℝ)-1)
      have hden : 0 < (n:ℝ)-1 := by linarith
      have hb : 0 ≤ b := div_nonneg (by linarith) hden.le
      have he : b*((n:ℝ)-1) = (n:ℝ)*d+s-1 := div_mul_cancel₀ _ hden.ne'
      have ha : 0 ≤ 1-s-b := by
        have hmul := mul_le_mul_of_nonneg_left ht (show (0:ℝ) ≤ n by positivity)
        by_contra! hnneg
        have hbad := mul_lt_mul_of_pos_right hnneg hden
        linarith
      let L := law3 n (1-s-b) b s 0 0 n 1 n 0 ha hb hs (by ring)
        (by omega) (by omega) (by omega)
      refine ⟨L, ⟨?_,?_⟩, ?_⟩
      · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
        ring
      · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
        linarith
      · rw [min_eq_left huv]
        simp [CountLaw.failure, CountLaw.expect, CountLaw.indicator, law3, L,
          Fin.sum_univ_three, show 0<n by omega, show 2≤n by omega]
    · let c := ((n:ℝ)*s-2*(1-(n:ℝ)*d))/((n:ℝ)-2)
      have hden : 0 < (n:ℝ)-2 := by linarith
      have hc : 0 ≤ c := div_nonneg (by linarith) hden.le
      have he : c*((n:ℝ)-2) = (n:ℝ)*s-2*(1-(n:ℝ)*d) :=
        div_mul_cancel₀ _ hden.ne'
      have hb : 0 ≤ 1-(n:ℝ)*d-c := by
        have hm := mul_lt_mul_of_pos_right (lt_of_not_ge h) (show (0:ℝ)<n by linarith)
        by_contra! hnneg
        have hbad := mul_lt_mul_of_pos_right hnneg hden
        linarith
      let L := law3 n ((n:ℝ)*d) (1-(n:ℝ)*d-c) c 0 2 n 1 0 0
        (by positivity) hb hc (by ring) (by omega) (by omega) (by omega)
      refine ⟨L, ⟨?_,?_⟩, ?_⟩
      · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
        linarith
      · simp [CountLaw.expect, law3, L, Fin.sum_univ_three]
      · rw [min_eq_left huv]
        simp [CountLaw.failure, CountLaw.expect, CountLaw.indicator, law3, L,
          Fin.sum_univ_three, show 2≤n by omega]
        ring

end EnergyLib.RingBlockBounds
