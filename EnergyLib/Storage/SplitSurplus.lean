-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.FirmSurplus

/-!
# Firm supply from one renewable pulse per two-hour block

The pulse may arrive in either hour. Arbitrary switching can put two dark hours
together. The result separates the discharge rating, stored energy, charging
rating and energy available after direct service and round-trip losses.
-/

@[expose] public section

namespace EnergyLib.Storage.FirmSurplus

noncomputable section

/-- `true` gives the early pulse and `false` gives the late pulse. -/
def splitProfile (G : ℝ) (a : Bool) (i : ℕ) : ℝ :=
  if i = (if a then 0 else 1) then G else 0

/-- For any conversion rule, one pulse must pay for one dark hour.
The store must be able to pay for two consecutive dark hours. -/
theorem split_orders_iff (G C D : ℝ) (d r : ℝ → ℝ)
    (hd : ∀ g, 0 ≤ d g) (hr : ∀ g, 0 ≤ r g)
    (hD : 0 ≤ D) (dark : r 0 - d 0 = -D) :
    AllOrders 2 0 C (fun a i => d (splitProfile G a i))
      (fun a i => r (splitProfile G a i)) ↔
      D ≤ r G - d G ∧ 2 * D ≤ C := by
  let demand := fun a i => d (splitProfile G a i)
  let refill := fun a i => r (splitProfile G a i)
  have hd' : ∀ a i, i < 2 → 0 ≤ demand a i := fun _ _ _ => hd _
  have hr' : ∀ a i, i < 2 → 0 ≤ refill a i := fun _ _ _ => hr _
  constructor
  · intro h
    have bal := ((allOrders_iff (day := 2) (by decide) hd' hr').mp h).1 true
    obtain ⟨_, _, _, hp⟩ := h (fun k => decide (k = 0))
    have run := (hp 3).drawdown_le (show 1 ≤ 3 by decide) le_rfl
    norm_num [cumEnergy, surplus, demand, refill, dayTrace, splitProfile,
      Finset.sum_range_succ] at bal run
    constructor
    · linarith only [bal, dark]
    · linarith only [run, dark]
  · rintro ⟨bal, cap⟩
    have hb (a : Bool) : 0 ≤ cumEnergy (surplus (demand a) (refill a)) 2 := by
      cases a <;> norm_num [cumEnergy, surplus, demand, refill, splitProfile,
        Finset.sum_range_succ] <;> linarith only [bal, dark]
    have hw (a : Bool) : maxDrawdown (surplus (demand a) (refill a)) 2 ≤ C / 2 := by
      rw [maxDrawdown_le_iff]
      intro i j hij hj
      interval_cases j <;> interval_cases i <;> cases a <;>
        norm_num [cumEnergy, surplus, demand, refill, splitProfile, Finset.sum_range_succ] <;>
        linarith only [hD, dark, bal, cap]
    have h := allOrders_double (day := 2) (reserve := 0) (by decide) hd' hr' hb hw
    rwa [show (0 : ℝ) + 2 * (C / 2) = C by ring] at h

variable {b : Battery} {G L : ℝ}

/-- The bright hour's available gain covers the dark hour precisely up to
the smaller of the charge-power and total-energy bounds. -/
theorem pulse_balance_iff (v : Valid b) (hG : 0 ≤ G) :
    L / b.discharge ≤ fill b L G - draw b L G ↔
      L ≤ b.charge * b.discharge * b.input ∧
      L ≤ G * b.charge * b.discharge / (1 + b.charge * b.discharge) := by
  have he := mul_pos v.charge v.discharge
  rw [le_div_iff₀ (add_pos zero_lt_one he)]
  rcases le_or_gt L G with h | h
  · rw [fill, draw, max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h),
      zero_div, sub_zero, div_le_iff₀ v.discharge]
    rcases le_total b.input (G - L) with hi | hi
    · rw [min_eq_left hi]
      have hm := mul_le_mul_of_nonneg_left hi he.le
      constructor
      · intro w
        constructor <;> linarith only [w, hm]
      · rintro ⟨w, _⟩
        linarith only [w]
    · rw [min_eq_right hi]
      have hm := mul_le_mul_of_nonneg_left hi he.le
      constructor
      · intro w
        constructor <;> linarith only [w, hm]
      · rintro ⟨_, w⟩
        linarith only [w]
  · rw [fill, max_eq_left (sub_nonpos.mpr h.le), min_eq_right v.input, mul_zero]
    have pos := div_pos (hG.trans_lt h) v.discharge
    have nn : 0 ≤ draw b L G := div_nonneg (le_max_left _ _) v.discharge.le
    constructor
    · intro w
      linarith only [w, pos, nn]
    · rintro ⟨_, w⟩
      have hm := mul_le_mul_of_nonneg_right h.le he.le
      linarith only [w, hm, hG, h]

/-- The four competing ceilings on constant kW, for one-hour slots. -/
def splitLimit (b : Battery) (G : ℝ) : ℝ :=
  min b.output (min (b.capacity * b.discharge / 2)
    (min (b.charge * b.discharge * b.input)
      (G * b.charge * b.discharge / (1 + b.charge * b.discharge))))

/-- The entire feasible interval, including the endpoint. -/
theorem split_firm_iff (v : Valid b) (hG : 0 ≤ G) :
    Firm b 2 (splitProfile G) L ↔ 0 ≤ L ∧ L ≤ splitLimit b G := by
  rw [firm_iff (day := 2) v (by decide)]
  refine and_congr_right fun hL => ?_
  have power : (∀ a i, i < 2 → L ≤ splitProfile G a i + b.output) ↔ L ≤ b.output := by
    constructor
    · intro h
      simpa [splitProfile] using h true 1 (by decide)
    · intro h a i _
      have hn : 0 ≤ splitProfile G a i := by
        unfold splitProfile
        by_cases ht : i = (if a then 0 else 1)
        · rwa [ite_eq_left ht]
        · rw [ite_eq_right ht]
      exact h.trans (le_add_of_nonneg_left hn)
  have dark : fill b L 0 - draw b L 0 = -(L / b.discharge) := by
    rw [fill, draw, max_eq_left (sub_nonpos.mpr hL), min_eq_right v.input,
      mul_zero, sub_zero, max_eq_right hL, zero_sub]
  have cap : 2 * (L / b.discharge) ≤ b.capacity ↔ L ≤ b.capacity * b.discharge / 2 := by
    rw [← mul_div_assoc, div_le_iff₀ v.discharge, le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    constructor <;> intro h <;> linarith only [h]
  rw [power, split_orders_iff G b.capacity (L / b.discharge) (draw b L) (fill b L)
    (fun _ => div_nonneg (le_max_left _ _) v.discharge.le)
    (fun _ => mul_nonneg v.charge.le (le_min v.input (le_max_left _ _)))
    (div_nonneg hL v.discharge.le) dark, pulse_balance_iff v hG, cap, splitLimit,
    le_min_iff, le_min_iff, le_min_iff]
  exact and_congr_right fun _ => and_comm

/-- A design lists the available pulse, usable stored energy, and input and output
ratings, in that order. The product order compares all four coordinates. -/
abbrev Design := ℝ × ℝ × ℝ × ℝ

/-- Retain the two conversion efficiencies and replace the ratings. -/
def resized (b : Battery) (z : Design) : Battery :=
  { b with capacity := z.2.1, input := z.2.2.1, output := z.2.2.2 }

/-- The four minimum ratings at a target load. -/
def required (b : Battery) (L : ℝ) : Design :=
  (L + L / (b.charge * b.discharge), 2 * L / b.discharge,
    L / (b.charge * b.discharge), L)

/-- Inverse sizing law. Larger storage cannot compensate for too little pulse
energy, and a larger pulse cannot compensate for inadequate battery ratings. -/
theorem split_design_iff (v : Valid b) (hG : 0 ≤ G) (hl : 0 ≤ L) :
    Firm b 2 (splitProfile G) L ↔
      required b L ≤ (G, b.capacity, b.input, b.output) := by
  have he := mul_pos v.charge v.discharge
  rw [split_firm_iff v hG, and_iff_right hl, splitLimit, le_min_iff, le_min_iff, le_min_iff]
  change _ ↔ L + L / (b.charge * b.discharge) ≤ G ∧
    2 * L / b.discharge ≤ b.capacity ∧ L / (b.charge * b.discharge) ≤ b.input ∧ L ≤ b.output
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), le_div_iff₀ (add_pos zero_lt_one he),
    ← le_sub_iff_add_le', div_le_iff₀ he, div_le_iff₀ v.discharge, div_le_iff₀ he]
  constructor
  · rintro ⟨ho, hc, hi, hg⟩
    exact ⟨by linarith only [hg], by linarith only [hc], by linarith only [hi], ho⟩
  · rintro ⟨hg, hc, hi, ho⟩
    exact ⟨ho, by linarith only [hc], by linarith only [hi], by linarith only [hg]⟩

/-- A retrofit can only increase installed ratings. The coordinatewise maximum
with the required design is attainable and below every feasible retrofit. -/
theorem least_upgrade (v : Valid b) (hG : 0 ≤ G) (hl : 0 ≤ L) :
    IsLeast {z : Design | (G, b.capacity, b.input, b.output) ≤ z ∧
      Firm (resized b z) 2 (splitProfile z.1) L}
      ((G, b.capacity, b.input, b.output) ⊔ required b L) := by
  let old : Design := (G, b.capacity, b.input, b.output)
  have test (z : Design) (hz : old ≤ z) :
      Firm (resized b z) 2 (splitProfile z.1) L ↔ required b L ≤ z := by
    have vz : Valid (resized b z) :=
      ⟨v.capacity.trans hz.2.1, v.input.trans hz.2.2.1, v.output.trans hz.2.2.2,
       v.charge, v.discharge, v.charge_le, v.discharge_le⟩
    exact split_design_iff vz (hG.trans hz.1) hl
  exact ⟨⟨le_sup_left, (test _ le_sup_left).mpr le_sup_right⟩,
    fun z hz => sup_le hz.1 ((test z hz.1).mp hz.2)⟩

/-- The least retrofit minimizes every cost that is nondecreasing in all ratings.
Costs may include thresholds and interactions, with no linearity assumption. -/
theorem least_upgrade_cost (v : Valid b) (hG : 0 ≤ G) (hl : 0 ≤ L)
    (cost : Design → ℝ) (hc : Monotone cost) :
    IsLeast (cost '' {z : Design | (G, b.capacity, b.input, b.output) ≤ z ∧
      Firm (resized b z) 2 (splitProfile z.1) L})
      (cost ((G, b.capacity, b.input, b.output) ⊔ required b L)) := by
  have h := least_upgrade v hG hl
  refine ⟨⟨_, h.1, rfl⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact hc (h.2 hz)

/-- The two consecutive dark hours limit firm supply to 1.5 kW even
though the mean available power is 3 kW and the energy ceiling is 2 kW. -/
theorem split_example (L : ℝ) :
    Firm { capacity := 3, input := 4, output := 3, charge := 1 / 2, discharge := 1 }
      2 (splitProfile 6) L ↔ 0 ≤ L ∧ L ≤ 3 / 2 := by
  have v : Valid { capacity := 3, input := 4, output := 3, charge := 1 / 2, discharge := 1 } := by
    constructor <;> norm_num
  rw [split_firm_iff v (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num [splitLimit, min_def]

end

end EnergyLib.Storage.FirmSurplus
