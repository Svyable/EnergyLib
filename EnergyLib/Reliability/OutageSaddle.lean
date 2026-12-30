-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.ReserveQuantile

/-!
# One outage law for every reserve price

Unit i has capacity aᵢ ≥ 0 kW and outage probability qᵢ. Dependence is
unrestricted. With one hour of exposure and a unit penalty per unserved
kWh, pay p per kW of firm reserve plus expected residual shortage.

A single finite law, constructed from the distinct marginal probabilities,
certifies the value simultaneously for every p in [0,1]. Its atoms are
nested outage sets. The proof uses a fractional selection of the worst p
mass, so prices need not belong to the probability grid. No independence,
time evolution, physical deliverability or device certification is implied.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.OutageSaddle

open Finset

/-- Left endpoint of the interval ending at x, including a zero floor. -/
def prev (s : Finset ℝ) (x : ℝ) : ℝ :=
  (insert 0 (s.filter fun y => y < x)).max' (insert_nonempty _ _)

/-- Mass induced by a cumulative function on a finite grid. -/
def stepMass (s : Finset ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - f (prev s x)

theorem prev_le (s : Finset ℝ) {x : ℝ} (hx : 0 ≤ x) : prev s x ≤ x := by
  refine max'_le _ _ _ ?_
  intro y hy
  rcases mem_insert.mp hy with rfl | h
  · exact hx
  · exact (mem_filter.mp h).2.le

/-- The finite CDF at a grid point is exactly the prescribed value. -/
theorem cdf (f : ℝ → ℝ) (hf : f 0 = 0) (s : Finset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (x : ℝ) (hx : x ∈ s) :
    (∑ y ∈ s, if y ≤ x then stepMass s f y else 0) = f x := by
  induction s using Finset.induction_on_max generalizing x with
  | empty => simp at hx
  | @insert a s hlt ih =>
    have ha : a ∉ s := fun h => (lt_irrefl a) (hlt a h)
    have hs' : ∀ y ∈ s, 0 ≤ y := fun y hy => hs y (mem_insert_of_mem hy)
    have rest :
        (∑ y ∈ s, if y ≤ x then stepMass (insert a s) f y else 0) =
        ∑ y ∈ s, if y ≤ x then stepMass s f y else 0 := by
      refine sum_congr rfl fun y hy => ?_
      have he : (insert a s).filter (fun z => z < y) = s.filter (fun z => z < y) := by
        rw [filter_insert, ite_eq_right (not_lt.mpr (hlt y hy).le)]
      simp only [stepMass, prev, he]
    rw [sum_insert ha, rest]
    rcases mem_insert.mp hx with heq | h
    · subst x
      rw [ite_eq_left le_rfl]
      rcases s.eq_empty_or_nonempty with he | hn
      · subst s
        have hz : (insert a (∅ : Finset ℝ)).filter (fun y => y < a) = ∅ := by
          rw [filter_insert, ite_eq_right (lt_irrefl a), filter_empty]
        simp only [stepMass, prev, hz]
        simp [hf]
      · let m := s.max' hn
        have hm : m ∈ s := max'_mem _ _
        have hprev : prev (insert a s) a = m := by
          apply le_antisymm
          · refine max'_le _ _ _ ?_
            intro y hy
            rcases mem_insert.mp hy with rfl | h
            · exact hs' _ hm
            · rcases mem_filter.mp h with ⟨h', hya⟩
              rcases mem_insert.mp h' with rfl | h''
              · exact (lt_irrefl _ hya).elim
              · exact le_max' _ _ h''
          · exact le_max' _ _ (mem_insert_of_mem
              (mem_filter.mpr ⟨mem_insert_of_mem hm, hlt m hm⟩))
        have he :
            (∑ y ∈ s, if y ≤ a then stepMass s f y else 0) =
            ∑ y ∈ s, if y ≤ m then stepMass s f y else 0 := by
          refine sum_congr rfl fun y hy => ?_
          rw [ite_eq_left (hlt y hy).le, ite_eq_left (show y ≤ m from le_max' _ _ hy)]
        rw [he, ih hs' m hm, stepMass, hprev, sub_add_cancel]
    · rw [ite_eq_right (not_le.mpr (hlt x h)), zero_add, ih hs' x h]

variable {ι Ω : Type*} [Fintype ι]

/-- A finite model of simultaneous forced outages. -/
structure Law (ι Ω : Type*) where
  support : Finset Ω
  weight : Ω → ℝ
  down : Ω → ι → Bool

def hit (L : Law ι Ω) (t : Ω) (i : ι) : ℝ :=
  if L.down t i then 1 else 0

def Fits (L : Law ι Ω) (q : ι → ℝ) : Prop :=
  (∀ t ∈ L.support, 0 ≤ L.weight t) ∧ (∑ t ∈ L.support, L.weight t) = 1 ∧
  ∀ i, (∑ t ∈ L.support, L.weight t * hit L t i) = q i

def loss (L : Law ι Ω) (a : ι → ℝ) (t : Ω) : ℝ :=
  ∑ i, a i * hit L t i

def cost (L : Law ι Ω) (a : ι → ℝ) (p r : ℝ) : ℝ :=
  p * r + ∑ t ∈ L.support, L.weight t * max 0 (loss L a t - r)

/-- Native weighted-scenario objective when rows are indexed by Fin n. -/
theorem cost_eq_quantile {n : ℕ} (L : Law ι (Fin n)) (h : L.support = univ)
    (a : ι → ℝ) (p r : ℝ) :
    cost L a p r = ReserveQuantile.cost L.weight (loss L a) p r := by
  rw [cost, h]
  rfl

def grid (q : ι → ℝ) : Finset ℝ := insert 1 (univ.image q)

/-- Small marginal probabilities give subsets of every larger outage event. -/
def nested (q : ι → ℝ) : Law ι ℝ where
  support := grid q
  weight := stepMass (grid q) id
  down x i := decide (x ≤ q i)

/-- Truncate the CDF at p. This may take just part of one atom. -/
def slice (q : ι → ℝ) (p : ℝ) : ℝ → ℝ :=
  stepMass (grid q) (fun x => min x p)

variable (q : ι → ℝ)

theorem grid_bounds (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) {x : ℝ} (hx : x ∈ grid q) :
    0 ≤ x ∧ x ≤ 1 := by
  rcases mem_insert.mp hx with rfl | h
  · exact ⟨zero_le_one, le_rfl⟩
  · obtain ⟨i, _, rfl⟩ := mem_image.mp h
    exact hq i

theorem grid_masses (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (f : ℝ → ℝ) (hf : f 0 = 0) :
    (∑ t ∈ grid q, stepMass (grid q) f t) = f 1 ∧
    ∀ i, (∑ t ∈ grid q, stepMass (grid q) f t * hit (nested q) t i) = f (q i) := by
  have h := cdf f hf (grid q) (fun _ ht => (grid_bounds q hq ht).1)
  constructor
  · refine Eq.trans ?_ (h 1 (mem_insert_self _ _))
    exact sum_congr rfl fun t ht => (ite_eq_left (grid_bounds q hq ht).2).symm
  · intro i
    refine Eq.trans ?_ (h (q i) (mem_insert_of_mem (mem_image_of_mem q (mem_univ i))))
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : t ≤ q i <;> simp [hit, nested, ht]

theorem nested_fits (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) : Fits (nested q) q := by
  have h := grid_masses q hq id rfl
  refine ⟨fun t ht => ?_, h.1, h.2⟩
  exact sub_nonneg.mpr (prev_le _ (grid_bounds q hq ht).1)

theorem slice_bounds (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (p : ℝ)
    {t : ℝ} (ht : t ∈ grid q) :
    0 ≤ slice q p t ∧ slice q p t ≤ (nested q).weight t := by
  have h := prev_le (grid q) (grid_bounds q hq ht).1
  change 0 ≤ min t p - min (prev (grid q) t) p ∧
    min t p - min (prev (grid q) t) p ≤ t - prev (grid q) t
  refine ⟨sub_nonneg.mpr (min_le_min h le_rfl), ?_⟩
  rcases le_total (prev (grid q) t) p with he | he
  · rw [min_eq_left he]
    exact sub_le_sub (min_le_left _ _) le_rfl
  · rw [min_eq_right he, min_eq_right (he.trans h), sub_self]
    exact sub_nonneg.mpr h

/-- Exposure left to the penalty market. A tie is covered by reserve. -/
def uncovered (a : ι → ℝ) (p : ℝ) (i : ι) : ℝ :=
  if q i < p then a i else 0

def reserve (a : ι → ℝ) (p : ℝ) : ℝ := ∑ i, (a i - uncovered q a p i)

def value (a : ι → ℝ) (p : ℝ) : ℝ := ∑ i, a i * min (q i) p

theorem reserve_bounds (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (p : ℝ) :
    0 ≤ reserve q a p ∧ reserve q a p ≤ ∑ i, a i := by
  unfold reserve
  constructor
  · refine sum_nonneg fun i _ => ?_
    unfold uncovered
    split <;> simp [ha i]
  · refine sum_le_sum fun i _ => ?_
    unfold uncovered
    split <;> simp [ha i]

theorem loss_sum (L : Law ι Ω) (v : Ω → ℝ) (a : ι → ℝ) :
    (∑ t ∈ L.support, v t * loss L a t) =
      ∑ i, a i * ∑ t ∈ L.support, v t * hit L t i := by
  simp only [loss, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun t _ => mul_left_comm _ _ _

/-- For any dependence structure, reserved units contribute no residual
shortage. The uncovered group alone gives an upper bound. -/
theorem hedge (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (p : ℝ)
    (L : Law ι Ω) (hL : Fits L q) :
    cost L a p (reserve q a p) ≤ value q a p := by
  have hb (t : Ω) : max 0 (loss L a t - reserve q a p) ≤
      loss L (uncovered q a p) t := by
    apply max_le
    · refine sum_nonneg fun i _ => ?_
      unfold uncovered hit
      split <;> split <;> simp [ha i]
    · unfold loss reserve
      rw [← sum_sub_distrib]
      refine sum_le_sum fun i _ => ?_
      unfold uncovered hit
      split <;> split <;> simp [ha i]
  calc
    _ ≤ p * reserve q a p + ∑ t ∈ L.support, L.weight t * loss L (uncovered q a p) t :=
      add_le_add le_rfl (sum_le_sum fun t ht => mul_le_mul_of_nonneg_left (hb t) (hL.1 t ht))
    _ = value q a p := by
      rw [loss_sum, reserve, mul_sum, ← sum_add_distrib, value]
      refine sum_congr rfl fun i _ => ?_
      rw [hL.2.2 i, uncovered]
      by_cases h : q i < p
      · rw [ite_eq_left h, min_eq_left h.le]
        ring
      · rw [ite_eq_right h, min_eq_right (not_lt.mp h)]
        ring

/-- Retain the first p mass of the same law for every price. -/
theorem adversary (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1) (a : ι → ℝ)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (r : ℝ) :
    value q a p ≤ cost (nested q) a p r := by
  have hm := grid_masses q hq (fun x => min x p) (min_eq_left hp)
  have hv : (∑ t ∈ (nested q).support, slice q p t) = p :=
    hm.1.trans (min_eq_right hp')
  have he : value q a p = ∑ t ∈ (nested q).support, slice q p t * loss (nested q) a t := by
    rw [loss_sum]
    exact sum_congr rfl fun i _ => congrArg (a i * ·) (hm.2 i).symm
  have hr : p * r = ∑ t ∈ (nested q).support, slice q p t * r := by
    rw [← sum_mul, hv]
  rw [he, cost, hr, ← sum_add_distrib]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨h₀, h₁⟩ := slice_bounds q hq p ht
  have h₂ := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (loss (nested q) a t - r)) h₀
  have h₃ := mul_le_mul_of_nonneg_right h₁ (le_max_left (0 : ℝ) (loss (nested q) a t - r))
  linarith

/-- An explicit saddle point for a continuum of prices. The *same* finite
outage law works simultaneously. Reserve is physically bounded, while the
lower certificate holds even against unrestricted real decisions. -/
theorem universal_saddle (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    Fits (nested q) q ∧ ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
      (0 ≤ reserve q a p ∧ reserve q a p ≤ ∑ i, a i) ∧
      cost (nested q) a p (reserve q a p) = value q a p ∧
      (∀ L : Law ι Ω, Fits L q → cost L a p (reserve q a p) ≤ value q a p) ∧
      ∀ r : ℝ, value q a p ≤ cost (nested q) a p r := by
  have hf := nested_fits q hq
  refine ⟨hf, fun p hp hp' => ⟨reserve_bounds q a ha p, ?_, hedge q a ha p,
    adversary q hq a hp hp'⟩⟩
  exact le_antisymm (hedge q a ha p _ hf) (adversary q hq a hp hp' _)


/-- Every subpopulation of mass p loses at most the capped marginal sum.
Each individual outage inside it is limited by both total masses. -/
theorem event_bound (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (L : Law ι Ω) (hL : Fits L q) (v : Ω → ℝ)
    (hv : ∀ t ∈ L.support, 0 ≤ v t ∧ v t ≤ L.weight t) :
    (∑ t ∈ L.support, v t * loss L a t) ≤ value q a (∑ t ∈ L.support, v t) := by
  rw [loss_sum, value]
  refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_min ?_ ?_) (ha i)
  · rw [← hL.2.2 i]
    refine sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hv t ht).2 ?_
    unfold hit
    split <;> norm_num
  · refine sum_le_sum fun t ht => ?_
    unfold hit
    split <;> simp [(hv t ht).1]

/-- The same law maximizes expected shortage at *every* fixed reserve,
even away from the optimal purchase. Select the competitor's shortage
event and use its probability as a supporting price. -/
theorem worst_at_every_reserve (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) (L : Law ι Ω) (hL : Fits L q)
    (r price : ℝ) : cost L a price r ≤ cost (nested q) a price r := by
  let v : Ω → ℝ := fun t => if r < loss L a t then L.weight t else 0
  have hv (t : Ω) (ht : t ∈ L.support) : 0 ≤ v t ∧ v t ≤ L.weight t := by
    unfold v
    split <;> simp [hL.1 t ht]
  let p := ∑ t ∈ L.support, v t
  have hp : 0 ≤ p := sum_nonneg fun t ht => (hv t ht).1
  have hp' : p ≤ 1 := (sum_le_sum fun t ht => (hv t ht).2).trans_eq hL.2.1
  have he : cost L a p r = ∑ t ∈ L.support, v t * loss L a t := by
    unfold cost p
    rw [sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    unfold v
    by_cases h : r < loss L a t
    · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h.le)]
      ring
    · rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr (not_lt.mp h))]
      ring
  have h : cost L a p r ≤ cost (nested q) a p r :=
    he.le.trans ((event_bound q a ha L hL v hv).trans (adversary q hq a hp hp' r))
  unfold cost at h ⊢
  exact add_le_add le_rfl (le_of_add_le_add_left h)

/-- In a 10 + 30 kW fleet with outage probabilities 3/5 and 1/5,
reserve at a price of 2/5 covers 10 kW. Worst total cost is 10. -/
theorem two_units :
    let q : Fin 2 → ℝ := fun i => if i = 0 then 3 / 5 else 1 / 5
    let a : Fin 2 → ℝ := fun i => if i = 0 then 10 else 30
    reserve q a (2 / 5) = 10 ∧ value q a (2 / 5) = 10 := by
  intro q a
  norm_num [reserve, uncovered, value, Fin.sum_univ_two, min_def, q, a]

end EnergyLib.Reliability.OutageSaddle
