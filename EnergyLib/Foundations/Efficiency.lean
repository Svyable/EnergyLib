-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Efficiency

Energy conversion algebra in consistent units, with explicit efficiency and positivity assumptions in follow-up tasks.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Efficiency

open scoped BigOperators
noncomputable section

/-- Delivered energy in kWh after one fractional conversion. -/
def conversionOutput (input efficiency : ℝ) : ℝ :=
  input * efficiency

/-- Energy lost (kWh). -/
def conversionLoss (input efficiency : ℝ) : ℝ :=
  input - conversionOutput input efficiency

/-- Net efficiency of sequential conversions. -/
def seriesEfficiency (n : ℕ) (η : Fin n → ℝ) : ℝ :=
  ∏ i, η i

/-- Input needed for prescribed output at positive efficiency. -/
def requiredInput (output efficiency : ℝ) : ℝ :=
  output / efficiency

/-- Round-trip efficiency of ideal no-leakage storage stages. -/
def roundTripEfficiency (chargeEfficiency dischargeEfficiency : ℝ) : ℝ :=
  chargeEfficiency * dischargeEfficiency

/-- Energy retained after repeated identical leakage-only steps. -/
def retainedEnergy (energy retention : ℝ) (periods : ℕ) : ℝ :=
  energy * retention ^ periods

/-- Electric energy required for heat output and positive coefficient of performance. -/
def thermalCOPInput (heat cop : ℝ) : ℝ :=
  heat / cop

/-- Ideal resistive energy loss in consistent W/A/ohm/hour units (Wh). -/
def lineLossEnergy (current resistance hours : ℝ) : ℝ :=
  current ^ 2 * resistance * hours

/-- Useful heat-equivalent energy under two fractional recovery factors. -/
def recoveredWasteHeat (waste fraction heatQuality : ℝ) : ℝ :=
  waste * fraction * heatQuality

/-- Energy-weighted mean efficiency for positive total input. -/
def weightedEfficiency (n : ℕ) (input efficiency : Fin n → ℝ) : ℝ :=
  (∑ i, conversionOutput (input i) (efficiency i)) / (∑ i, input i)

end
end EnergyLib.Foundations.Efficiency
