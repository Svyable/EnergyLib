-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Storage Operations

Grid-side energies in kWh; efficiencies are fractions, positive for division. Retention represents a prescribed per-step fraction.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.StorageOperations

open scoped BigOperators
noncomputable section

/-- Net stored kWh, charge/discharge are grid-side energy and discharge efficiency positive. -/
def storedIncrement (charge discharge chargeEfficiency dischargeEfficiency : ℝ) : ℝ :=
  chargeEfficiency * charge - discharge / dischargeEfficiency

/-- One step with retention fraction and prescribed net stored kWh. -/
def storageStep (state retained increment : ℝ) : ℝ :=
  retained * state + increment

/-- Feasible stored kWh interval. -/
def storageBounds (reserve capacity state : ℝ) : Prop :=
  reserve ≤ state ∧ state ≤ capacity

/-- Charge energy limited by constant input power over a period. -/
def chargeLimit (charge power hours : ℝ) : Prop :=
  0 ≤ charge ∧ charge ≤ power * hours

/-- Discharge energy limited by constant output power over a period. -/
def dischargeLimit (discharge power hours : ℝ) : Prop :=
  0 ≤ discharge ∧ discharge ≤ power * hours

/-- Total stored-energy change from grid-side charging and discharging. -/
def storageNetEnergy (n : ℕ) (charge discharge : Fin n → ℝ) (ηc ηd : ℝ) : ℝ :=
  ∑ t, storedIncrement (charge t) (discharge t) ηc ηd

/-- Stored kWh above required reserve. -/
def usableStoredEnergy (state reserve : ℝ) : ℝ :=
  max 0 (state - reserve)

/-- Grid-side deliverable kWh ignoring power cap; efficiency nonnegative. -/
def deliverableEnergy (state reserve ηd : ℝ) : ℝ :=
  ηd * usableStoredEnergy state reserve

/-- Ideal discharge duration in hours at positive power. -/
def durationAtPower (storedEnergy power : ℝ) : ℝ :=
  storedEnergy / power

/-- Zero total stored-energy change required for a cyclic lossless-retention schedule. -/
def cyclicStoredBalance (n : ℕ) (charge discharge : Fin n → ℝ) (ηc ηd : ℝ) : Prop :=
  storageNetEnergy n charge discharge ηc ηd = 0

end
end EnergyLib.Foundations.StorageOperations
