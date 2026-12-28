-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Emissions

Consistent modeled carbon-equivalent mass and currency units. No empirical intensity or policy recommendation.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Emissions

open scoped BigOperators
noncomputable section

/-- Direct carbon-equivalent mass (kgCO₂e) from kWh and kg/kWh. -/
def directEmissions (energy intensity : ℝ) : ℝ :=
  energy * intensity

/-- Aggregate direct emissions mass from multiple sources. -/
def portfolioEmissions (n : ℕ) (energy intensity : Fin n → ℝ) : ℝ :=
  ∑ i, directEmissions (energy i) (intensity i)

/-- Average emitted mass per kWh, positive energy required. -/
def emissionsIntensity (emissions energy : ℝ) : ℝ :=
  emissions / energy

/-- Signed reduction in kgCO₂e against specified baseline. -/
def avoidedEmissions (baseline replacement : ℝ) : ℝ :=
  baseline - replacement

/-- Model carbon charge (currency) at price per kgCO₂e. -/
def carbonCost (emissions price : ℝ) : ℝ :=
  emissions * price

/-- Upper aggregate emissions cap in kgCO₂e. -/
def emissionsBudget (n : ℕ) (energy intensity : Fin n → ℝ) (budget : ℝ) : Prop :=
  portfolioEmissions n energy intensity ≤ budget

/-- Average modeled direct+embodied carbon mass per lifetime kWh. -/
def lifecycleIntensity (embodied operational lifetimeEnergy : ℝ) : ℝ :=
  (embodied + operational) / lifetimeEnergy

/-- Avoided carbon mass from replacing energy source under equal kWh. -/
def replacementSavings (energy oldIntensity newIntensity : ℝ) : ℝ :=
  energy * (oldIntensity - newIntensity)

/-- Marginal comparison in currency/kgCO₂e for positive avoided mass. -/
def abatementCostPerKg (additionalCost avoided : ℝ) : ℝ :=
  additionalCost / avoided

/-- Expected emissions mass under scenario weights. -/
def emissionsExposure (n : ℕ) (weight emissions : Fin n → ℝ) : ℝ :=
  ∑ i, weight i * emissions i

end
end EnergyLib.Foundations.Emissions
