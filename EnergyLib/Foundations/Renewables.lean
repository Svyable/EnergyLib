-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Renewables

Ideal energy availability models. They omit weather prediction, detailed equipment physics, and performance guarantees.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Renewables

open scoped BigOperators
noncomputable section

/-- Ideal constant solar output kWh from kW/m², m², fraction, hours. -/
def solarEnergy (irradiance area efficiency hours : ℝ) : ℝ :=
  irradiance * area * efficiency * hours

/-- Ideal kinetic wind power in watts before turbine extraction. -/
def availableWindPower (density sweptArea speed : ℝ) : ℝ :=
  density * sweptArea * speed ^ 3 / 2

/-- Ideal extracted power clipped at nameplate in consistent units. -/
def turbinePower (available extraction nameplate : ℝ) : ℝ :=
  min nameplate (available * extraction)

/-- Ideal hydropower energy kWh from consistent SI and duration seconds. -/
def hydroEnergy (density gravity flow head efficiency seconds : ℝ) : ℝ :=
  density * gravity * flow * head * efficiency * seconds / 3600000

/-- Dimensionless realized energy fraction of nameplate maximum. -/
def capacityFactor (energy nameplate hours : ℝ) : ℝ :=
  energy / (nameplate * hours)

/-- Available kW at each period for given fractional availability. -/
def renewablePotential (n : ℕ) (availability : Fin n → ℝ) (nameplate : ℝ) : Fin n → ℝ :=
  fun t => nameplate * availability t

/-- Unused renewable potential in kW. -/
def curtailedPower (potential dispatched : ℝ) : ℝ :=
  max 0 (potential - dispatched)

/-- Fraction of total energy from renewables, positive total needed. -/
def renewableShare (renewable total : ℝ) : ℝ :=
  renewable / total

/-- Combined contemporaneous renewable kW. -/
def complementaryOutput (n : ℕ) (solar wind : Fin n → ℝ) : Fin n → ℝ :=
  fun t => solar t + wind t

/-- Annual energy estimate kWh from kW and dimensionless capacity factor. -/
def annualEnergy (nameplate factor yearHours : ℝ) : ℝ :=
  nameplate * factor * yearHours

end
end EnergyLib.Foundations.Renewables
