-- SPDX-License-Identifier: 0BSD
module

public import LineValue

/-!
# Firm service under one capital ceiling

The left coordinate of a plan is service in [0,1]. All other coordinates
are divisible project quantities, shared by every outage. Cut rows price
the interaction between corridors and local firm power.
-/

@[expose] public noncomputable section
namespace EnergyLib.GridReserve.Portfolio

open MathEconLibExamples.GridCuts
open MathEconLib.Optimization

variable {W I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
variable (G : Grid W I J) (d : W → I → ℝ) (c : J → ℝ)

/-- Add the requested fraction of a new demand profile. -/
def atService (t : ℝ) : Grid W I J :=
  { G with need := fun w i => G.need w i + t * d w i }

def weight (r : W × Finset I) : ℝ := ∑ i ∈ r.2, d r.1 i

omit [Fintype J] in
theorem shifted (t : ℝ) (r : W × Finset I) :
    (atService G d t).deficit r = G.deficit r + t * weight d r := by
  simp only [Grid.deficit, atService, weight, Finset.sum_add_distrib, Finset.mul_sum]
  ring

/-- Budget, service ceiling, and one row per outage and cut. -/
def rows : Matrix (Bool ⊕ (W × Finset I)) (Unit ⊕ J) ℝ := Matrix.of fun r j =>
  match r, j with
  | .inl false, .inl _ => 0
  | .inl false, .inr a => c a
  | .inl true, .inl _ => 1
  | .inl true, .inr _ => 0
  | .inr s, .inl _ => weight d s
  | .inr s, .inr a => -G.relief s a

def limits (B : ℝ) : Bool ⊕ (W × Finset I) → ℝ
  | .inl false => B
  | .inl true => 1
  | .inr r => -G.deficit r

def objective : Unit ⊕ J → ℝ
  | .inl _ => 1
  | .inr _ => 0

theorem score (z : Unit ⊕ J → ℝ) :
    dotProduct objective z = z (.inl ()) := by
  simp [dotProduct, Fintype.sum_sum_type, objective]

def Plan (B t : ℝ) (x : J → ℝ) : Prop :=
  0 ≤ t ∧ t ≤ 1 ∧ dotProduct c x ≤ B ∧ (atService G d t).Secure x

theorem encode (B : ℝ) (z : Unit ⊕ J → ℝ) :
    FiniteLP.Feasible (rows G d c) (limits G B) z ↔
      Plan G d c B (z (.inl ())) (fun a => z (.inr a)) := by
  have cash : (rows G d c).mulVec z (.inl false) =
      dotProduct c (fun a => z (.inr a)) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rows]
  have top : (rows G d c).mulVec z (.inl true) = z (.inl ()) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rows]
  have cut (r : W × Finset I) : (rows G d c).mulVec z (.inr r) =
      weight d r * z (.inl ()) - G.relief.mulVec (fun a => z (.inr a)) r := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, rows,
      sub_eq_add_neg]
  rw [Plan, Grid.secure_iff]
  change _ ↔ _ ∧ _ ∧ _ ∧ _ ∧ ∀ r, (atService G d (z (.inl ()))).deficit r ≤
    G.relief.mulVec (fun a => z (.inr a)) r
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn _, top.symm.trans_le (h (.inl true)), cash.symm.trans_le (h (.inl false)), fun a => hn _, ?_⟩
    intro r
    have hr := h (.inr r)
    rw [cut, limits] at hr
    rw [shifted]
    linarith
  · rintro ⟨ht, hu, hb, hx, h⟩
    constructor
    · rintro (⟨⟩ | a)
      · exact ht
      · exact hx a
    · rintro (b | r)
      · cases b
        · rw [cash, limits]
          exact hb
        · rw [top, limits]
          exact hu
      · rw [cut, limits]
        have hr := h r
        rw [shifted] at hr
        linarith

variable [Fintype W]

/-- The same price vector bounds every alternative budget. -/
theorem ceiling {B t : ℝ} {x : J → ℝ} {p : Bool ⊕ (W × Finset I) → ℝ}
    (hx : Plan G d c B t x) (hp : FiniteLP.Covers (rows G d c) objective p) :
    t ≤ dotProduct (limits G B) p := by
  let z : Unit ⊕ J → ℝ := Sum.elim (fun _ => t) x
  have hf := (encode G d c B z).mpr hx
  exact (score z).symm.trans_le (FiniteLP.weak hf hp)

/-- Existence, price equality, and global optimality with outage redispatch. -/
theorem optimum {B u : ℝ} {y : J → ℝ} (start : Plan G d c B u y) :
    ∃ t x p, Plan G d c B t x ∧ FiniteLP.Covers (rows G d c) objective p ∧
      t = dotProduct (limits G B) p ∧ ∀ v z, Plan G d c B v z → v ≤ t := by
  let seed : Unit ⊕ J → ℝ := Sum.elim (fun _ => u) y
  have hf := (encode G d c B seed).mpr start
  obtain ⟨z, p, hz, hp, he⟩ := FiniteLP.strong (c := objective) hf
    ⟨1, fun a ha => (score a).trans_le ((encode G d c B a).mp ha).2.1⟩
  rw [score] at he
  exact ⟨_, _, p, (encode G d c B z).mp hz, hp, he,
    fun _ _ h => (ceiling G d c h hp).trans_eq he.symm⟩

omit [Fintype J] in
theorem reprice (B D : ℝ) (p : Bool ⊕ (W × Finset I) → ℝ) :
    dotProduct (limits G D) p =
      dotProduct (limits G B) p + (D - B) * p (.inl false) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_bool, limits]
  ring

theorem budget_bound {B D t v : ℝ} {x : J → ℝ} {p : Bool ⊕ (W × Finset I) → ℝ}
    (hp : FiniteLP.Covers (rows G d c) objective p)
    (he : t = dotProduct (limits G B) p) (hx : Plan G d c D v x) :
    v ≤ t + (D - B) * p (.inl false) := by
  rw [he, ← reprice]
  exact ceiling G d c hx hp

/-- At strictly larger budgets every matching budget price is weakly lower. -/
theorem diminishing {B D t v : ℝ} {x y : J → ℝ}
    {p q : Bool ⊕ (W × Finset I) → ℝ} (h : B < D)
    (hx : Plan G d c B t x) (hy : Plan G d c D v y)
    (hp : FiniteLP.Covers (rows G d c) objective p)
    (hq : FiniteLP.Covers (rows G d c) objective q)
    (he : t = dotProduct (limits G B) p) (hf : v = dotProduct (limits G D) q) :
    q (.inl false) ≤ p (.inl false) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr h)
  linarith [budget_bound G d c hp he hy, budget_bound G d c hq hf hx]

/-- Desk example. The two receiving cuts and the whole-grid cut suffice
for the upper bound. The displayed dispatch imports 8/3 and 16/3 kW. -/
theorem example_bound (t l r x y : ℝ) (hy : 0 ≤ y)
    (west : 6*t ≤ l+x) (east : 6*t ≤ r+y) (hub : 12*t ≤ 8+x+y)
    (money : 20*l+30*r+100*x+120*y ≤ 480) : t ≤ 8/9 := by
  linarith

theorem example_attains :
    ∃ l r x y : ℝ, 0 ≤ l ∧ 0 ≤ r ∧ 0 ≤ x ∧ 0 ≤ y ∧ l+r ≤ 8 ∧
      6*(8/9) ≤ l+x ∧ 6*(8/9) ≤ r+y ∧ 20*l+30*r+100*x+120*y = 480 := by
  exact ⟨8/3, 16/3, 8/3, 0, by norm_num⟩

end EnergyLib.GridReserve.Portfolio
