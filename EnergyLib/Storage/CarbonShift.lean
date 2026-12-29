-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.Bids
public import EnergyLib.Foundations.Emissions
public import EnergyLib.Foundations.StorageOperations

/-!
# Carbon-aware time shifting

One prescribed storage cycle purchases grid-side kWh now and displaces grid-side
kWh later. The native storage recurrence gives the delivered fraction. Marginal
grid intensities are supplied in kgCO₂e/kWh, prices in currency/kWh, and the
carbon price in currency/kgCO₂e. The carbon ledger compares against the
specified displaced-output baseline; it is not lifecycle emissions or a
claim about actual marginal grid emissions.

We reuse the native one-cycle bid optimum, but additionally impose a carbon
allowance and prove the price/quantity frontier. No capacity feasibility
beyond the externally supplied feasible charge cap is asserted.
-/

@[expose] public noncomputable section
namespace EnergyLib.Storage.CarbonShift

open EnergyLib.Foundations
open EnergyLib.Foundations.Emissions EnergyLib.Foundations.Planning

/-- Grid-side delivered kWh per purchased kWh, including a prescribed
retained fraction between the charge and discharge intervals. -/
def cycleFactor (ηc ηd retain : ℝ) : ℝ :=
  Efficiency.roundTripEfficiency ηc ηd * retain

/-- The exact delivered energy for an initially and finally empty battery
under the native two-step recurrence. -/
theorem empty_cycle_iff {q d ηc ηd retain : ℝ} (hηd : 0 < ηd) :
    StorageOperations.storageStep
      (StorageOperations.storageStep 0 1
        (StorageOperations.storedIncrement q 0 ηc ηd))
      retain (StorageOperations.storedIncrement 0 d ηc ηd) = 0 ↔
      d = q * cycleFactor ηc ηd retain := by
  unfold StorageOperations.storageStep StorageOperations.storedIncrement
    cycleFactor Efficiency.roundTripEfficiency
  simp only [mul_zero, zero_div, sub_zero, zero_add, zero_sub]
  constructor
  · intro h
    have he : d / ηd = retain * (ηc * q) := by linarith only [h]
    have hm := (div_eq_iff (ne_of_gt hηd)).mp he
    nlinarith only [hm]
  · intro h
    have he : d / ηd = retain * (ηc * q) := by
      apply (div_eq_iff (ne_of_gt hηd)).mpr
      nlinarith only [h]
    rw [he]
    ring

/-- Net carbon mass per purchased kWh relative to displaced later generation. -/
def carbonSlope (r chargeIntensity displacedIntensity : ℝ) : ℝ :=
  chargeIntensity - r * displacedIntensity

/-- Net operational carbon change in kgCO₂e against that baseline. -/
def netCarbon (q r chargeIntensity displacedIntensity : ℝ) : ℝ :=
  directEmissions q chargeIntensity -
    directEmissions (q * r) displacedIntensity

theorem netCarbon_eq (q r ci co : ℝ) :
    netCarbon q r ci co = q * carbonSlope r ci co := by
  unfold netCarbon directEmissions carbonSlope
  ring

/-- Positive energy purchase reduces carbon exactly when the conversion-adjusted
displaced intensity exceeds the charging intensity. -/
theorem no_carbon_increase_iff {q r ci co : ℝ} (hq : 0 < q) :
    netCarbon q r ci co ≤ 0 ↔ ci ≤ r * co := by
  rw [netCarbon_eq, carbonSlope]
  constructor
  · intro h
    by_contra hn
    exact (not_lt_of_ge h) (mul_pos hq (sub_pos.mpr (lt_of_not_ge hn)))
  · intro h
    exact mul_nonpos_of_nonneg_of_nonpos hq.le (sub_nonpos.mpr h)

/-- Incremental economic margin, including the specified carbon charge. -/
def carbonMargin (q b s r ci co τ : ℝ) : ℝ :=
  storageArbitrageMargin q b s r - carbonCost (netCarbon q r ci co) τ

/-- Price carbon on the two metered energies, then reuse the native bid. -/
theorem margin_adjusted (q b s r ci co τ : ℝ) :
    carbonMargin q b s r ci co τ =
      storageArbitrageMargin q (b + τ * ci) (s + τ * co) r := by
  unfold carbonMargin storageArbitrageMargin carbonCost netCarbon directEmissions
  ring

theorem margin_spread (q b s r ci co τ : ℝ) :
    carbonMargin q b s r ci co τ =
      q * (s * r - b - τ * carbonSlope r ci co) := by
  unfold carbonMargin storageArbitrageMargin carbonCost netCarbon
    directEmissions carbonSlope
  ring

/-- Carbon-increasing storage breaks even only below the exact price ceiling. -/
theorem increasing_break_even_iff {q b s r ci co τ : ℝ}
    (hq : 0 < q) (hd : 0 < carbonSlope r ci co) :
    0 ≤ carbonMargin q b s r ci co τ ↔
      τ ≤ (s * r - b) / carbonSlope r ci co := by
  rw [margin_spread, mul_nonneg_iff_of_pos_left hq, sub_nonneg, le_div_iff₀ hd]

/-- For carbon-abating storage, the price threshold reverses. Signed energy
prices and signed net financial spread are permitted. -/
theorem abating_break_even_iff {q b s r ci co τ : ℝ}
    (hq : 0 < q) (hd : carbonSlope r ci co < 0) :
    0 ≤ carbonMargin q b s r ci co τ ↔
      (b - s * r) / (-carbonSlope r ci co) ≤ τ := by
  rw [margin_spread, mul_nonneg_iff_of_pos_left hq,
    div_le_iff₀ (neg_pos.mpr hd)]
  constructor <;> intro h <;> nlinarith only [h]

/-- Feasible input cap after a nonnegative net carbon allowance is imposed. -/
def carbonCap (cap allowance r ci co : ℝ) : ℝ :=
  if 0 < carbonSlope r ci co then min cap (allowance / carbonSlope r ci co)
  else cap

/-- Externally supplied feasible charge cap intersected with carbon budget. -/
def feasible (cap allowance r ci co q : ℝ) : Prop :=
  q ∈ Set.Icc 0 cap ∧ netCarbon q r ci co ≤ allowance

/-- Exact feasible interval; a carbon-neutral or abating cycle consumes no
positive allowance. A negative allowance is a different mandatory-abatement model. -/
theorem feasible_iff {cap allowance r ci co q : ℝ} (hA : 0 ≤ allowance) :
    feasible cap allowance r ci co q ↔
      q ∈ Set.Icc 0 (carbonCap cap allowance r ci co) := by
  unfold feasible carbonCap
  rw [netCarbon_eq]
  by_cases hd : 0 < carbonSlope r ci co
  · rw [ite_eq_left hd]
    constructor
    · rintro ⟨hq, hb⟩
      exact ⟨hq.1, le_min hq.2 ((le_div_iff₀ hd).mpr hb)⟩
    · intro hq
      exact ⟨⟨hq.1, (le_min_iff.mp hq.2).1⟩,
        (le_div_iff₀ hd).mp (le_min_iff.mp hq.2).2⟩
  · rw [ite_eq_right hd]
    constructor
    · exact And.left
    · intro hq
      exact ⟨hq, (mul_nonpos_of_nonneg_of_nonpos hq.1 (le_of_not_gt hd)).trans hA⟩

/-- The capped optimum is always attainable, including zero allowance and
a tie at the adjusted price. -/
theorem best {cap allowance : ℝ} (hc : 0 ≤ cap) (ha : 0 ≤ allowance)
    (b s r ci co τ : ℝ) :
    IsGreatest ((fun q => carbonMargin q b s r ci co τ) ''
      {q | feasible cap allowance r ci co q})
      (carbonCap cap allowance r ci co *
        max ((s + τ * co) * r - (b + τ * ci)) 0) := by
  have hset : {q | feasible cap allowance r ci co q} =
      Set.Icc 0 (carbonCap cap allowance r ci co) :=
    Set.ext fun _ => feasible_iff ha
  have hcap : 0 ≤ carbonCap cap allowance r ci co := by
    unfold carbonCap
    split
    · exact le_min hc (div_nonneg ha (le_of_lt ‹0 < carbonSlope r ci co›))
    · exact hc
  rw [hset]
  simp only [margin_adjusted]
  exact Bids.best hcap (b + τ * ci) (s + τ * co) r

/-- Complete optimizer characterization: the carbon cap binds when the
adjusted spread is strictly profitable, zero purchase when strictly costly,
and every feasible purchase ties at equality. -/
theorem optimal_iff {cap allowance q b s r ci co τ : ℝ}
    (ha : 0 ≤ allowance) (hq : feasible cap allowance r ci co q) :
    IsMaxOn (fun x => carbonMargin x b s r ci co τ)
        {x | feasible cap allowance r ci co x} q ↔
      (b + τ * ci < (s + τ * co) * r → q = carbonCap cap allowance r ci co) ∧
      ((s + τ * co) * r < b + τ * ci → q = 0) := by
  have hset : {x | feasible cap allowance r ci co x} =
      Set.Icc 0 (carbonCap cap allowance r ci co) :=
    Set.ext fun _ => feasible_iff ha
  rw [hset]
  simp only [margin_adjusted]
  exact Bids.optimal_iff ((feasible_iff ha).mp hq)

/-- Cheap energy is not necessarily low-carbon energy after storage loss.
A 10 kWh cap and 1 kg allowance permit only 5 kWh at these intensities. -/
theorem profitable_but_polluting :
    0 < carbonMargin 10 (1/10) (3/10) (4/5) (3/5) (1/2) 0 ∧
    0 < netCarbon 10 (4/5) (3/5) (1/2) ∧
    carbonCap 10 1 (4/5) (3/5) (1/2) = 5 ∧
    carbonMargin 5 (1/10) (3/10) (4/5) (3/5) (1/2) (7/10) = 0 := by
  norm_num [carbonMargin, storageArbitrageMargin, carbonCost, netCarbon,
    directEmissions, carbonCap, carbonSlope]

/-- A shift that loses money without carbon pricing can become valuable for
abatement. The two margins have opposite signs in this prescribed example. -/
theorem abatement_can_pay :
    carbonMargin 10 (3/10) (1/4) (4/5) (1/10) (1/2) 0 < 0 ∧
    netCarbon 10 (4/5) (1/10) (1/2) < 0 ∧
    0 < carbonMargin 10 (3/10) (1/4) (4/5) (1/10) (1/2) (1/2) := by
  norm_num [carbonMargin, storageArbitrageMargin, carbonCost, netCarbon,
    directEmissions]

end EnergyLib.Storage.CarbonShift
