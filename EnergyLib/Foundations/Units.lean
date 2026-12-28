-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Units

Explicit unit conventions, not dimensional types. Period hours are nonnegative and denominators used for physical interpretation must be strictly positive.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Units

open scoped BigOperators
noncomputable section

/-- Energy in kWh from constant kW and duration in hours. -/
def energyFromPower (power hours : ℝ) : ℝ :=
  power * hours

/-- Average kW from kWh over a positive duration. -/
def averagePower (energy hours : ℝ) : ℝ :=
  energy / hours

/-- Convert MWh to kWh. -/
def mwhToKwh (energy : ℝ) : ℝ :=
  1000 * energy

/-- Convert joules to kWh. -/
def joulesToKwh (energy : ℝ) : ℝ :=
  energy / 3600000

/-- Total energy from possibly unequal period lengths. -/
def weightedEnergy (n : ℕ) (power duration : Fin n → ℝ) : ℝ :=
  ∑ t, power t * duration t

/-- Total physical duration of finite intervals. -/
def totalHours (n : ℕ) (duration : Fin n → ℝ) : ℝ :=
  ∑ t, duration t

/-- Duration-weighted mean kW; positive total duration required for inference. -/
def timeAveragePower (n : ℕ) (power duration : Fin n → ℝ) : ℝ :=
  weightedEnergy n power duration / totalHours n duration

/-- Signed average kW change per hour. -/
def powerRamp (before after hours : ℝ) : ℝ :=
  (after - before) / hours

/-- Ideal sensible heat in units consistent with mass and specific heat. -/
def heatEnergy (mass specificHeat deltaTemperature : ℝ) : ℝ :=
  mass * specificHeat * deltaTemperature

/-- Stored energy per unit volume, volume positive for physical interpretation. -/
def energyDensity (energy volume : ℝ) : ℝ :=
  energy / volume

end
end EnergyLib.Foundations.Units
