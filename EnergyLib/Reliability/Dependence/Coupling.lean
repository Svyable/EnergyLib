-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic

/-!
# Joint laws with known marginals

Two finite sources have known masses `a` and `b`. Their joint law is unknown.
This file builds joint laws as second differences of a function of two
cumulative masses, so that both marginals hold by telescoping.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- `P` is a joint law with marginals `a` and `b`. -/
structure Joint (a : ι → ℝ) (b : κ → ℝ) (P : ι → κ → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  row : ∀ i, ∑ j, P i j = a i
  col : ∀ j, ∑ i, P i j = b j

/-- Nonnegative masses with total one. -/
structure Masses (a : ι → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ a i
  total : ∑ i, a i = 1

/-- Mass that a joint law gives to an event. -/
def eventMass (P : ι → κ → ℝ) (A : ι → κ → Prop) [∀ i j, Decidable (A i j)] : ℝ :=
  ∑ i, ∑ j, if A i j then P i j else 0

/-- Mass of an event when the sources are independent. -/
def independentMass (a : ι → ℝ) (b : κ → ℝ) (A : ι → κ → Prop) [∀ i j, Decidable (A i j)] : ℝ :=
  eventMass (fun i j => a i * b j) A

theorem joint_independent {a : ι → ℝ} {b : κ → ℝ} (ha : Masses a) (hb : Masses b) :
    Joint a b fun i j => a i * b j :=
  ⟨fun i j => mul_nonneg (ha.nonneg i) (hb.nonneg j),
    fun i => by rw [← mul_sum, hb.total, mul_one],
    fun j => by rw [← sum_mul, ha.total, one_mul]⟩

theorem Joint.total {a : ι → ℝ} {b : κ → ℝ} {P : ι → κ → ℝ} (h : Joint a b P) (ha : Masses a) :
    ∑ i, ∑ j, P i j = 1 := by
  simp_rw [h.row, ha.total]

theorem eventMass_not {a : ι → ℝ} {b : κ → ℝ} {P : ι → κ → ℝ} (h : Joint a b P) (ha : Masses a)
    (A : ι → κ → Prop) [∀ i j, Decidable (A i j)] :
    eventMass P (fun i j => ¬ A i j) = 1 - eventMass P A := by
  rw [← h.total ha, eventMass, eventMass, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by by_cases hA : A i j <;> simp [hA]

section Order

variable [LinearOrder ι] [LinearOrder κ]

/-- Mass strictly below an outcome. -/
def before (a : ι → ℝ) (i : ι) : ℝ := ∑ k with k < i, a k

omit [Fintype ι] in
private theorem telescope_aux (a : ι → ℝ) (g : ℝ → ℝ) (s : Finset ι) :
    ∑ i ∈ s, (g (∑ k ∈ s with k < i, a k + a i) - g (∑ k ∈ s with k < i, a k)) =
      g (∑ i ∈ s, a i) - g 0 := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert m s hm ih =>
    have hn : m ∉ s := fun h => lt_irrefl _ (hm m h)
    have h1 : (insert m s).filter (· < m) = s := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨rfl | h, hx⟩
        · exact absurd hx (lt_irrefl _)
        · exact h
      · exact fun h => ⟨.inr h, hm x h⟩
    have h2 : ∀ i ∈ s, (insert m s).filter (· < i) = s.filter (· < i) := fun i hi => by
      rw [filter_insert, ite_eq_right (not_lt.2 (hm i hi).le)]
    have h3 := (sum_congr rfl fun i hi => by rw [h2 i hi] : ∑ i ∈ s,
      (g (∑ k ∈ insert m s with k < i, a k + a i) - g (∑ k ∈ insert m s with k < i, a k)) = _).trans
        ih
    rw [sum_insert hn, h3, h1, sum_insert hn, add_comm (a m)]
    ring

/-- Increments along the cumulative masses telescope. -/
theorem telescope (a : ι → ℝ) (g : ℝ → ℝ) :
    ∑ i, (g (before a i + a i) - g (before a i)) = g (∑ i, a i) - g 0 :=
  telescope_aux a g univ

theorem before_nonneg {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) : 0 ≤ before a i :=
  sum_nonneg fun k _ => ha k

theorem before_add_le {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {i k : ι} (h : i < k) :
    before a i + a i ≤ before a k := by
  have hn : i ∉ univ.filter (· < i) := by simp
  rw [before, add_comm, ← sum_insert hn]
  refine sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => ha x
  simp only [mem_insert, mem_filter, mem_univ, true_and] at hx ⊢
  rcases hx with rfl | hx
  · exact h
  · exact hx.trans h

theorem before_add_le_total {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (i : ι) :
    before a i + a i ≤ ∑ k, a k := by
  have hn : i ∉ univ.filter (· < i) := by simp
  rw [before, add_comm, ← sum_insert hn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ha x

/-- Mass of one cell: the second difference of `C` over cumulative masses. -/
def cell (C : ℝ → ℝ → ℝ) (a : ι → ℝ) (b : κ → ℝ) (i : ι) (j : κ) : ℝ :=
  (C (before a i + a i) (before b j + b j) - C (before a i) (before b j + b j)) -
    (C (before a i + a i) (before b j) - C (before a i) (before b j))

theorem cell_row (C : ℝ → ℝ → ℝ) (a : ι → ℝ) {b : κ → ℝ} (hb : Masses b) (i : ι) :
    ∑ j, cell C a b i j =
      (C (before a i + a i) 1 - C (before a i) 1) - (C (before a i + a i) 0 - C (before a i) 0) := by
  have := telescope b fun y => C (before a i + a i) y - C (before a i) y
  rw [hb.total] at this
  exact this

theorem cell_col (C : ℝ → ℝ → ℝ) {a : ι → ℝ} (b : κ → ℝ) (ha : Masses a) (j : κ) :
    ∑ i, cell C a b i j =
      (C 1 (before b j + b j) - C 1 (before b j)) - (C 0 (before b j + b j) - C 0 (before b j)) := by
  have := telescope a fun x => C x (before b j + b j) - C x (before b j)
  rw [ha.total] at this
  rw [← this]
  exact sum_congr rfl fun i _ => by unfold cell; ring

/-- A cumulative function with uniform marginals gives a joint law. -/
theorem joint_cell {C : ℝ → ℝ → ℝ} {a : ι → ℝ} {b : κ → ℝ} (ha : Masses a) (hb : Masses b)
    (h0 : ∀ x, 0 ≤ x → x ≤ 1 → C x 0 = 0) (h0' : ∀ y, 0 ≤ y → y ≤ 1 → C 0 y = 0)
    (h1 : ∀ x, 0 ≤ x → x ≤ 1 → C x 1 = x) (h1' : ∀ y, 0 ≤ y → y ≤ 1 → C 1 y = y)
    (h2 : ∀ x x' y y', x ≤ x' → y ≤ y' → 0 ≤ (C x' y' - C x y') - (C x' y - C x y)) :
    Joint a b (cell C a b) := by
  have xa : ∀ i, 0 ≤ before a i ∧ before a i ≤ before a i + a i ∧ before a i + a i ≤ 1 := fun i =>
    ⟨before_nonneg ha.nonneg i, by linarith [ha.nonneg i],
      ha.total ▸ before_add_le_total ha.nonneg i⟩
  have xb : ∀ j, 0 ≤ before b j ∧ before b j ≤ before b j + b j ∧ before b j + b j ≤ 1 := fun j =>
    ⟨before_nonneg hb.nonneg j, by linarith [hb.nonneg j],
      hb.total ▸ before_add_le_total hb.nonneg j⟩
  refine ⟨fun i j => h2 _ _ _ _ (xa i).2.1 (xb j).2.1, fun i => ?_, fun j => ?_⟩
  · obtain ⟨p, q, r⟩ := xa i
    rw [cell_row C a hb, h1 _ (p.trans q) r, h1 _ p (q.trans r), h0 _ (p.trans q) r,
      h0 _ p (q.trans r)]
    ring
  · obtain ⟨p, q, r⟩ := xb j
    rw [cell_col C b ha, h1' _ (p.trans q) r, h1' _ p (q.trans r), h0' _ (p.trans q) r,
      h0' _ p (q.trans r)]
    ring

end Order

theorem posPart_supermodular {x x' y y' c : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    0 ≤ (max 0 (x' + y' - c) - max 0 (x + y' - c)) - (max 0 (x' + y - c) - max 0 (x + y - c)) := by
  rcases max_cases 0 (x' + y' - c) with h1 | h1 <;> rcases max_cases 0 (x + y' - c) with h2 | h2 <;>
    rcases max_cases 0 (x' + y - c) with h3 | h3 <;> rcases max_cases 0 (x + y - c) with h4 | h4 <;>
    linarith

/-- The lowest `M` of one source meets the lowest `M` of the other in reverse
order. The rest is also paired in reverse order. -/
def lowBlock (M x y : ℝ) : ℝ := max 0 (min x M + min y M - M)

def highBlock (M x y : ℝ) : ℝ := max 0 (max x M + max y M - (1 + M))

def twoBlock (M x y : ℝ) : ℝ := lowBlock M x y + highBlock M x y

theorem twoBlock_zero {M x : ℝ} (h1 : M ≤ 1) (h0 : 0 ≤ M) (hx : x ≤ 1) : twoBlock M x 0 = 0 := by
  rw [twoBlock, lowBlock, highBlock, min_eq_left h0, max_eq_right h0,
    max_eq_left (by linarith [min_le_right x M]), max_eq_left (by linarith [max_le hx h1]), add_zero]

theorem twoBlock_one {M x : ℝ} (h1 : M ≤ 1) (h0 : 0 ≤ M) (hx : 0 ≤ x) : twoBlock M x 1 = x := by
  rw [twoBlock, lowBlock, highBlock, min_eq_right h1, max_eq_left h1,
    max_eq_right (by linarith [le_min hx h0]), max_eq_right (by linarith [le_max_right x M])]
  linarith [min_add_max x M]

theorem twoBlock_comm (M x y : ℝ) : twoBlock M x y = twoBlock M y x := by
  unfold twoBlock lowBlock highBlock
  rw [add_comm (min x M), add_comm (max x M)]

theorem joint_twoBlock [LinearOrder ι] [LinearOrder κ] {a : ι → ℝ} {b : κ → ℝ} (ha : Masses a)
    (hb : Masses b) {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1) : Joint a b (cell (twoBlock M) a b) := by
  refine joint_cell ha hb (fun x _ hx => twoBlock_zero h1 h0 hx)
    (fun y _ hy => by rw [twoBlock_comm]; exact twoBlock_zero h1 h0 hy)
    (fun x hx _ => twoBlock_one h1 h0 hx)
    (fun y hy _ => by rw [twoBlock_comm]; exact twoBlock_one h1 h0 hy) fun x x' y y' hx hy => ?_
  have e1 := posPart_supermodular (c := M) (min_le_min_right M hx) (min_le_min_right M hy)
  have e2 := posPart_supermodular (c := 1 + M) (max_le_max_right M hx) (max_le_max_right M hy)
  unfold twoBlock lowBlock highBlock
  linarith

/-- The low block puts no mass on a cell whose corner is already past `M`. -/
theorem lowBlock_cell_zero {M x x' y y' : ℝ} (h0 : 0 ≤ M) (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : x ≤ x') (hy : y ≤ y') (h : M ≤ x + y) :
    (lowBlock M x' y' - lowBlock M x y') - (lowBlock M x' y - lowBlock M x y) = 0 := by
  have key : ∀ u v, x ≤ u → y ≤ v → lowBlock M u v = min u M + min v M - M := fun u v hu hv => by
    refine max_eq_right ?_
    rcases min_cases u M with h1 | h1 <;> rcases min_cases v M with h2 | h2 <;>
      rw [h1.1, h2.1] <;> linarith
  rw [key _ _ hx hy, key _ _ le_rfl hy, key _ _ hx le_rfl, key _ _ le_rfl le_rfl]
  ring

/-- **Attaining joint law.** If every cut of a downward closed event costs at
least `M`, the two-block law gives the event mass at least `M`. -/
theorem le_eventMass_twoBlock [LinearOrder ι] [LinearOrder κ] {a : ι → ℝ} {b : κ → ℝ}
    (ha : Masses a) (hb : Masses b) {A : ι → κ → Prop} [∀ i j, Decidable (A i j)]
    (hA : ∀ i j j', j' ≤ j → A i j → A i j') {M : ℝ} (h0 : 0 ≤ M) (h1 : M ≤ 1)
    (hM : ∀ i, M ≤ before a i + ∑ j, if A i j then b j else 0) :
    M ≤ eventMass (cell (twoBlock M) a b) A := by
  have split : ∀ i j, cell (twoBlock M) a b i j =
      cell (lowBlock M) a b i j + cell (highBlock M) a b i j := fun i j => by
    unfold cell twoBlock; ring
  have high : ∀ i j, 0 ≤ cell (highBlock M) a b i j := fun i j =>
    posPart_supermodular (max_le_max_right M (by linarith [ha.nonneg i]))
      (max_le_max_right M (by linarith [hb.nonneg j]))
  have low : ∀ i j, ¬ A i j → cell (lowBlock M) a b i j = 0 := fun i j hn => by
    refine lowBlock_cell_zero h0 (before_nonneg ha.nonneg i) (before_nonneg hb.nonneg j)
      (by linarith [ha.nonneg i]) (by linarith [hb.nonneg j]) ((hM i).trans ?_)
    gcongr
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hb.nonneg k
    simp only [mem_filter, mem_univ, true_and] at hk ⊢
    by_contra hc
    exact hn (hA i k j (not_lt.1 hc) hk)
  have all : ∑ i, ∑ j, cell (lowBlock M) a b i j = M := by
    have := telescope a fun x => lowBlock M x 1 - lowBlock M x 0
    simp_rw [cell_row (lowBlock M) a hb]
    rw [ha.total] at this
    have e : ∀ x, 0 ≤ x → lowBlock M x 1 - lowBlock M x 0 = min x M := fun x hx => by
      rw [lowBlock, lowBlock, min_eq_right h1, min_eq_left h0,
        max_eq_right (by linarith [le_min hx h0]), max_eq_left (by linarith [min_le_right x M])]
      ring
    rw [e 1 zero_le_one, e 0 le_rfl, min_eq_right h1, min_eq_left h0, sub_zero] at this
    exact (sum_congr rfl fun i _ => by ring).trans this
  refine all.symm.le.trans ?_
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases h : A i j
  · rw [ite_eq_left h, split]; linarith [high i j]
  · rw [ite_eq_right h, low i j h]

end EnergyLib.Reliability.Dependence
