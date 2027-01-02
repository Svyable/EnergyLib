-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Contingencies
public import EnergyLib.Storage.RenewableSizing
public import Mathlib.Data.Fintype.Powerset

/-!
# Firm capacity against a fractional event budget

Event intensity x j in [0,1] simultaneously changes demand and arc ratings.
The adversary spends at most k + α units, 0 ≤ α ≤ 1. The operator sees the
whole intensity vector before routing. For each region the exact stress
interpolates the two neighboring integer budgets. Divide by regional size
only after adding the base deficit and subtracting the shortage allowance.

This uses the directed lossless transport model. The common capacity is firm
and local at every node. All capacities, net needs and shortages are in kW
for a single interval. Intensities are dimensionless, not probabilities.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Fractional

open Finset EnergyLib.Reliability.FleetSecurity EnergyLib.Grid.Contingencies

variable {J : Type*} [Fintype J] (p : J → ℝ) (k : ℕ) (α : ℝ)

/-- Admissible simultaneous intensities, including continuous deratings. -/
def Allowed (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧ (∑ j, x j) ≤ (k : ℝ) + α

/-- The integer optimum obtained from the existing fleet certificate. -/
def peak : ℝ := ∑ j ∈ (exists_certificate p k).choose, p j

/-- Every valid fleet certificate computes the same peak. -/
theorem peak_eq {s : Finset J} {t : ℝ} (h : Certificate p k s t) :
    peak p k = thresholdCost p k t := by
  unfold peak
  obtain ⟨v, hv, _⟩ := (exists_certificate p k).choose_spec
  apply le_antisymm (loss_le_threshold p k _ hv.1 h.2.1)
  rw [loss_eq_threshold p k hv, ← loss_eq_threshold p k h]
  exact loss_le_threshold p k s h.1 hv.2.1

/-- Neighboring budgets share a shadow price, even at ties and saturation.
The two sets differ by at most the unit bought with the extra slot. -/
theorem adjacent [DecidableEq J] :
    ∃ A B : Finset J, ∃ t : ℝ, Certificate p k A t ∧ Certificate p (k + 1) B t ∧
      (A = B ∨ ∃ j ∈ B, A = B.erase j) := by
  classical
  obtain ⟨B, u, h, _⟩ := exists_certificate p (k + 1)
  obtain ⟨hb, hu, hfull, hin, hout⟩ := h
  by_cases he : B.card = k + 1
  · obtain ⟨j, hj, hmin⟩ := exists_min_image B p (card_pos.mp (by omega))
    have ht : 0 ≤ p j := hu.trans (hin j hj)
    have hm (i : J) (hi : i ∉ B) : p i ≤ p j := (hout i hi).trans (hin j hj)
    have ha : (B.erase j).card = k := by
      have := card_erase_add_one hj
      omega
    refine ⟨B.erase j, B, p j, ⟨ha.le, ht, Or.inl ha, ?_, ?_⟩,
      ⟨hb, ht, Or.inl he, hmin, hm⟩, Or.inr ⟨j, hj, rfl⟩⟩
    · exact fun i hi => hmin i (mem_of_mem_erase hi)
    · intro i hi
      by_cases hij : i = j
      · rw [hij]
      · exact hm i (fun hB => hi (mem_erase.mpr ⟨hij, hB⟩))
  · have hu0 := hfull.resolve_left he
    exact ⟨B, B, u, ⟨by omega, hu, Or.inr hu0, hin, hout⟩,
      ⟨hb, hu, hfull, hin, hout⟩, Or.inl rfl⟩

/-- Interpolate each region's two integer optima before taking any grid maximum. -/
def charge : ℝ := (1 - α) * peak p k + α * peak p (k + 1)

/-- A matching continuous upper certificate and an attaining event vector.
The vector has at most one coordinate strictly between zero and one. -/
theorem sharp_charge (ha : 0 ≤ α) (hb : α ≤ 1) :
    ∃ x : J → ℝ, Allowed k α x ∧
      (∀ i j, 0 < x i → x i < 1 → 0 < x j → x j < 1 → i = j) ∧
      (∑ j, x j * p j) = charge p k α ∧
      ∀ y : J → ℝ, Allowed k α y → (∑ j, y j * p j) ≤ charge p k α := by
  classical
  obtain ⟨A, B, t, hA, hB, hclose⟩ := adjacent p k
  let x : J → ℝ := fun j => (if j ∈ A then 1 - α else 0) + (if j ∈ B then α else 0)
  have hx : Allowed k α x := by
    constructor
    · intro j
      unfold x
      split_ifs <;> constructor <;> linarith
    · have h₁ : (A.card : ℝ) ≤ k := by exact_mod_cast hA.1
      have h₂ : (B.card : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hB.1
      simp only [x, sum_add_distrib, sum_ite_mem_eq, sum_const, nsmul_eq_mul]
      linarith only [mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hb),
        mul_le_mul_of_nonneg_right h₂ ha]
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · have integral (i : J) (h : i ∈ A ↔ i ∈ B) (hi : 0 < x i) (hi' : x i < 1) :
        False := by
      by_cases hmem : i ∈ B
      · have hA' := h.mpr hmem
        simp only [x, ite_eq_left hmem, ite_eq_left hA'] at hi'
        linarith
      · simp [x, h, hmem] at hi
    intro i j hi hi' hj hj'
    rcases hclose with h | ⟨a, _, h⟩
    · exact (integral i (by rw [h]) hi hi').elim
    have forced (u : J) (hu : 0 < x u) (hu' : x u < 1) : u = a := by
      by_contra hn
      exact integral u (by simp [h, hn]) hu hu'
    exact (forced i hi hi').trans (forced j hj hj').symm
  · simp only [x, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_mem_eq,
      ← Finset.mul_sum]
    rw [charge, peak_eq p k hA, peak_eq p (k + 1) hB,
      loss_eq_threshold p k hA, loss_eq_threshold p (k + 1) hB]
  · intro y hy
    have bound (j : J) : y j * p j ≤ y j * t + max 0 (p j - t) := by
      rcases le_total (p j) t with h | h
      · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (hy.1 j).1) (le_max_left _ _)
      · rw [max_eq_right (sub_nonneg.mpr h)]
        linarith [mul_le_mul_of_nonneg_right (hy.1 j).2 (sub_nonneg.mpr h)]
    have hs := Finset.sum_le_sum (s := univ) (fun j _ => bound j)
    rw [sum_add_distrib, ← Finset.sum_mul] at hs
    rw [charge, peak_eq p k hA, peak_eq p (k + 1) hB, thresholdCost, thresholdCost,
      Nat.cast_add, Nat.cast_one]
    linarith only [hs, mul_le_mul_of_nonneg_right hy.2 hA.2.1]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (d : ι → ℝ) (C : ι → ι → ℝ) (shock : J → ι → ℝ) (loss : J → ι → ι → ℝ)

/-- Demand and damage share the same intensity for each event. -/
def need (x : J → ℝ) : ι → ℝ :=
  postD d (fun j i => x j * shock j i) univ

/-- Overlapping damage is additive. Negative capacities are not clipped. -/
def rating (x : J → ℝ) : ι → ι → ℝ :=
  postC C (fun j u i => x j * loss j u i) univ

/-- Convert a fractional stress into one scalar exposure per event and region. -/
theorem stress_gap (x : J → ℝ) (S : Finset ι) (b : ℝ) :
    gap (need d shock x) (rating C loss x) b S =
      gap d C 0 S - S.card * b + ∑ j, x j * exposure shock loss S j := by
  unfold need rating
  rw [gap_post]
  congr 1
  · simp only [gap, sub_zero, sum_sub_distrib, sum_const, nsmul_eq_mul]
    ring
  · apply sum_congr rfl
    intro j _
    simp only [exposure, incoming, mul_add, Finset.mul_sum]

/-- One common allowance must work with adaptive dispatch after every shock. -/
def SecureAt (b limit : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : J → ℝ, Allowed k α x →
    ∃ f, Box (rating C loss x) f ∧ excess (need d shock x) f b ≤ limit

/-- Required allowance per node. Only nonempty regions impose a constraint. -/
def capacityFloor (limit : ℝ) : ℝ :=
  EnergyLib.Storage.scaleFloor (fun S : Finset ι => (S.card : ℝ))
    (fun S => gap d C 0 S + charge (exposure shock loss S) k α - limit)

variable {k α d C shock loss}

/-- The adversary can target any region. The operator must route the whole
realized grid with a single flow. -/
theorem secureAt_iff (ha : 0 ≤ α) (hb : α ≤ 1)
    (hC : ∀ x, Allowed k α x → 0 ≤ rating C loss x)
    {limit : ℝ} (hl : 0 ≤ limit) (b : ℝ) :
    SecureAt k α d C shock loss b limit ↔ capacityFloor k α d C shock loss limit ≤ b := by
  rw [capacityFloor, EnergyLib.Storage.scaleFloor_le_iff]
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun S hs => (div_le_iff₀ hs).mpr ?_⟩
    obtain ⟨x, hx, _, he, _⟩ := sharp_charge (exposure shock loss S) k α ha hb
    have hg := (budget_iff (need d shock x) _ (hC x hx) b limit).mp (h x hx) S
    rw [stress_gap, he] at hg
    linarith only [hg]
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x hx => (budget_iff (need d shock x) _ (hC x hx) b limit).mpr ?_⟩
    intro S
    rcases S.eq_empty_or_nonempty with hz | hs
    · subst S
      simpa [gap, incoming] using hl
    · have hp : 0 < (S.card : ℝ) := by exact_mod_cast card_pos.mpr hs
      have hr := (div_le_iff₀ hp).mp (h S hp)
      obtain ⟨_, _, _, _, hu⟩ := sharp_charge (exposure shock loss S) k α ha hb
      rw [stress_gap]
      linarith only [hr, hu x hx]

/-- The formula is attained, including at a tie or a zero floor. -/
theorem least_capacity (ha : 0 ≤ α) (hb : α ≤ 1)
    (hC : ∀ x, Allowed k α x → 0 ≤ rating C loss x)
    {limit : ℝ} (hl : 0 ≤ limit) :
    IsLeast {b | SecureAt k α d C shock loss b limit}
      (capacityFloor k α d C shock loss limit) :=
  ⟨(secureAt_iff (d := d) (shock := shock) ha hb hC hl _).mpr le_rfl,
    fun b h => (secureAt_iff (d := d) (shock := shock) ha hb hC hl b).mp h⟩

/-- A failed nonnegative bid has a witness with at most one partly activated
event and a nonempty region that defeats all feasible dispatches. -/
theorem refute_bid (ha : 0 ≤ α) (hb : α ≤ 1)
    {b limit : ℝ} (h0 : 0 ≤ b) (h : b < capacityFloor k α d C shock loss limit) :
    ∃ x : J → ℝ, Allowed k α x ∧
      (∀ i j, 0 < x i → x i < 1 → 0 < x j → x j < 1 → i = j) ∧
      ∃ S : Finset ι, S.Nonempty ∧
        limit < gap (need d shock x) (rating C loss x) b S ∧
        ∀ f, Box (rating C loss x) f → limit < excess (need d shock x) f b := by
  have hn := h.not_ge
  rw [capacityFloor, EnergyLib.Storage.scaleFloor_le_iff, and_iff_right h0] at hn
  push Not at hn
  obtain ⟨S, hs, hrow⟩ := hn
  obtain ⟨x, hx, hf, he, _⟩ := sharp_charge (exposure shock loss S) k α ha hb
  have hg : limit < gap (need d shock x) (rating C loss x) b S := by
    rw [stress_gap, he]
    linarith only [(lt_div_iff₀ hs).mp hrow]
  exact ⟨x, hx, hf, S, card_pos.mp (by exact_mod_cast hs), hg,
    fun f hbox => hg.trans_le (gap_le_excess _ hbox b S)⟩

end EnergyLib.Grid.Fractional
