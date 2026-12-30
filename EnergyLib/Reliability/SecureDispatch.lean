-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.OutageSaddle
public import EnergyLib.Reliability.FleetSecurity
public import EnergyLib.Dispatch.RampTree

/-!
# Optimal reserve subject to both security and dispatch constraints

A single contracted kW amount is also the initial setpoint in a specified
ramp test. A separate N−k stress test requires that same amount to cover a
contingency. The economic test prices a one-hour loss against all finite
couplings of fixed outage probabilities. The N−k test is a hard procurement
rule, not a restriction on the support of the economic stress distribution.

The three tests concern a shared scalar. Dispatch feasibility after a
particular joint physical outage would require additional network, energy
and information assumptions.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.SecureDispatch

open EnergyLib.Dispatch.RampTree
open EnergyLib.Foundations.Reliability
open EnergyLib.Reliability.FleetSecurity
open EnergyLib.Reliability.OutageSaddle

variable {ι Ω : Type*} [Fintype ι]

/-- The cost at every real decision has a supporting affine lower bound.
The event of strictly positive shortage supplies a valid slope even at a tie. -/
theorem supporting_line (L : Law ι Ω) (hw : ∀ t ∈ L.support, 0 ≤ L.weight t)
    (a : ι → ℝ) (p x : ℝ) :
    ∃ m : ℝ, ∀ y : ℝ, m * (y - x) ≤ cost L a p y - cost L a p x := by
  let v : Ω → ℝ := fun t => if x < loss L a t then L.weight t else 0
  refine ⟨p - ∑ t ∈ L.support, v t, fun y => ?_⟩
  have h : (∑ t ∈ L.support, v t) * (x - y) ≤
      (∑ t ∈ L.support, L.weight t * max 0 (loss L a t - y)) -
      ∑ t ∈ L.support, L.weight t * max 0 (loss L a t - x) := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun t ht => ?_
    unfold v
    by_cases he : x < loss L a t
    · rw [ite_eq_left he, max_eq_right (sub_nonneg.mpr he.le)]
      linarith only [mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (loss L a t - y)) (hw t ht)]
    · rw [ite_eq_right he, max_eq_left (sub_nonpos.mpr (not_lt.mp he)),
        zero_mul, mul_zero, sub_zero]
      exact mul_nonneg (hw t ht) (le_max_left _ _)
  unfold cost
  linarith only [h]

def clip (lo hi x : ℝ) : ℝ := max lo (min hi x)

/-- A minimizer remains optimal after projection onto a closed interval. -/
theorem clip_best (f : ℝ → ℝ)
    (hs : ∀ x : ℝ, ∃ m : ℝ, ∀ y : ℝ, m * (y - x) ≤ f y - f x)
    {lo hi x y : ℝ} (hx : ∀ z, f x ≤ f z) (hl : lo ≤ y) (hu : y ≤ hi) :
    f (clip lo hi x) ≤ f y := by
  unfold clip
  rcases lt_or_ge x lo with h | h
  · rw [min_eq_right (h.le.trans (hl.trans hu)), max_eq_left h.le]
    obtain ⟨m, hm⟩ := hs lo
    have hm0 : 0 ≤ m := by
      by_contra! hn
      linarith only [hm x, hx lo, mul_pos_of_neg_of_neg hn (sub_neg.mpr h)]
    linarith only [hm y, mul_nonneg hm0 (sub_nonneg.mpr hl)]
  rcases lt_or_ge hi x with he | he
  · rw [min_eq_left he.le, max_eq_right (hl.trans hu)]
    obtain ⟨m, hm⟩ := hs hi
    have hm0 : m ≤ 0 := by
      by_contra! hn
      linarith only [hm x, hx hi, mul_pos hn (sub_pos.mpr he)]
    linarith only [hm y, mul_nonneg_of_nonpos_of_nonpos hm0 (sub_nonpos.mpr hu)]
  rw [min_eq_right he, max_eq_right h]
  exact hx y

def admissible (a : ι → ℝ) (k : ℕ) (d base : ℝ) (tree : Tree) (r : ℝ) : Prop :=
  Secure a k d base r ∧ runs tree r

def floorKW (a : ι → ℝ) (s : Finset ι) (d base : ℝ) (tree : Tree) : ℝ :=
  max (reserveRequirement d base (∑ i ∈ s, a i)) (band tree).lower

variable (a : ι → ℝ) (k : ℕ) (d base : ℝ) (tree : Tree)
    {s : Finset ι} {t : ℝ}

theorem admissible_iff (hc : Certificate a k s t) (r : ℝ) :
    admissible a k d base tree r ↔
      (band tree).valid ∧ floorKW a s d base tree ≤ r ∧ r ≤ (band tree).upper := by
  obtain ⟨hb, hmin⟩ := least_reserve a k d base hc
  change Secure a k d base (reserveRequirement d base (∑ i ∈ s, a i)) at hb
  rw [admissible, runs_iff, viable_iff, accepts, floorKW, max_le_iff]
  constructor
  · rintro ⟨hr, hv, hl, hu⟩
    exact ⟨hv, ⟨hmin hr, hl⟩, hu⟩
  · rintro ⟨hv, ⟨hr, hl⟩, hu⟩
    exact ⟨⟨hb.1.trans hr, fun u h => (hb.2 u h).trans (add_le_add le_rfl hr)⟩, hv, hl, hu⟩

/-- One subset certificate and two scalar endpoints decide feasibility. -/
theorem exists_iff (hc : Certificate a k s t) :
    (∃ r, admissible a k d base tree r) ↔
      (band tree).valid ∧ floorKW a s d base tree ≤ (band tree).upper := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨hv, hl, hu⟩ := (admissible_iff a k d base tree hc r).mp hr
    exact ⟨hv, hl.trans hu⟩
  · rintro ⟨hv, h⟩
    exact ⟨_, (admissible_iff a k d base tree hc _).mpr ⟨hv, le_rfl, h⟩⟩

/-- Exact constrained minimax contract. A common certificate supplies
the decision, an executable causal dispatch and a worst-case outage law. -/
theorem constrained_saddle (hc : Certificate a k s t)
    (hf : ∃ r, admissible a k d base tree r) (ha : ∀ i, 0 ≤ a i)
    (q : ι → ℝ) (hq : ∀ i, 0 ≤ q i ∧ q i ≤ 1)
    (p : ℝ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    let r := clip (floorKW a s d base tree) (band tree).upper (reserve q a p)
    admissible a k d base tree r ∧ Fits (nested q) q ∧
      (∀ L : Law ι Ω, Fits L q → cost L a p r ≤ cost (nested q) a p r) ∧
      ∀ y, admissible a k d base tree y → cost (nested q) a p r ≤ cost (nested q) a p y := by
  intro r
  obtain ⟨hv, hle⟩ := (exists_iff a k d base tree hc).mp hf
  have hn := nested_fits q hq
  refine ⟨(admissible_iff a k d base tree hc r).mpr
    ⟨hv, le_max_left _ _, max_le hle (min_le_left _ _)⟩, hn,
    fun L hL => worst_at_every_reserve q hq a ha L hL r p, ?_⟩
  intro y hy
  obtain ⟨_, hl, hu⟩ := (admissible_iff a k d base tree hc y).mp hy
  exact clip_best (cost (nested q) a p) (supporting_line _ hn.1 a p)
    (fun z => (hedge q a ha p _ hn).trans (adversary q hq a hp hp' z)) hl hu

end EnergyLib.Reliability.SecureDispatch
