-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic
public import EnergyLib.Foundations.Units

/-!
# Demand Supply

Finite power profiles in kW; durations in hours. Nonnegative demand and supply are assumptions for physical conclusions.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.DemandSupply

open scoped BigOperators
noncomputable section

/-- Signed unmet power before balancing (kW). -/
def netDemand (demand supply : ℝ) : ℝ :=
  demand - supply

/-- Positive unmet power (kW). -/
def powerShortfall (demand supply : ℝ) : ℝ :=
  max 0 (netDemand demand supply)

/-- Positive surplus power (kW). -/
def powerSurplus (demand supply : ℝ) : ℝ :=
  max 0 (supply - demand)

/-- Served power when demand and available supply are nonnegative (kW). -/
def servedPower (demand available : ℝ) : ℝ :=
  min demand available

/-- Unserved energy across finite schedule (kWh). -/
def unservedEnergy (n : ℕ) (demand supply duration : Fin n → ℝ) : ℝ :=
  ∑ t, powerShortfall (demand t) (supply t) * duration t

/-- Load shifting preserves duration-weighted energy in kWh. -/
def loadShift (n : ℕ) (original shifted duration : Fin n → ℝ) : Prop :=
  Units.weightedEnergy n original duration = Units.weightedEnergy n shifted duration

/-- Peak-cap feasibility condition (kW). -/
def peakDemand (n : ℕ) (demand : Fin n → ℝ) (ceiling : ℝ) : Prop :=
  ∀ t, demand t ≤ ceiling

/-- Instantaneous feasible load adjustment interval (kW). -/
def shiftableLoad (baseline lower upper : ℝ) : Prop :=
  lower ≤ baseline ∧ baseline ≤ upper

/-- Aggregate simultaneous power demand (kW). -/
def aggregateDemand (n : ℕ) (load : Fin n → ℝ) : ℝ :=
  ∑ i, load i

/-- Dimensionless fractional planning margin for positive peak. -/
def reserveMargin (capacity peak : ℝ) : ℝ :=
  (capacity - peak) / peak

end
end EnergyLib.Foundations.DemandSupply
