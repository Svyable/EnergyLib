-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Reliability

Finite scenario loss and availability accounting. Weights are nonnegative and sum to one for probabilistic interpretations.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Reliability

open scoped BigOperators
noncomputable section

/-- Expected unserved kWh for nonnegative normalized scenario weights. -/
def scenarioEUE (n : ℕ) (weight unserved : Fin n → ℝ) : ℝ :=
  ∑ i, weight i * unserved i

/-- Probability of positive shortage for normalized weights. -/
def lossOfLoadWeight (n : ℕ) (weight shortage : Fin n → ℝ) : ℝ :=
  ∑ i, if 0 < shortage i then weight i else 0

/-- Duration-weighted shortage hours for one path. -/
def expectedShortageHours (n : ℕ) (shortage duration : Fin n → ℝ) : ℝ :=
  ∑ t, if 0 < shortage t then duration t else 0

/-- Robust capacity adequacy across finite scenarios. -/
def adequateInAllScenarios (n : ℕ) (capacity demand : Fin n → ℝ) : Prop :=
  ∀ i, demand i ≤ capacity i

/-- Single-scenario firm-capacity retirement condition (kW). -/
def firmRetirementFeasible (firm retirement demand replacement : ℝ) : Prop :=
  0 ≤ retirement ∧ retirement ≤ firm ∧ demand ≤ firm - retirement + replacement

/-- Additional reserve kW for specified contingency. -/
def reserveRequirement (demand available contingency : ℝ) : ℝ :=
  max 0 (demand + contingency - available)

/-- Expected available kW of all-or-nothing outage model. -/
def availabilityExpectation (nameplate survivalProbability : ℝ) : ℝ :=
  nameplate * survivalProbability

/-- Monetary loss assigned to unserved energy under linear valuation. -/
def valueLostLoad (energy valuePerKwh : ℝ) : ℝ :=
  energy * valuePerKwh

/-- Expected loss budget in units of loss. -/
def riskBudget (n : ℕ) (weight loss : Fin n → ℝ) (limit : ℝ) : Prop :=
  scenarioEUE n weight loss ≤ limit

/-- Expected loss above threshold (stop-loss transform). -/
def tailExcess (n : ℕ) (weight loss : Fin n → ℝ) (threshold : ℝ) : ℝ :=
  ∑ i, weight i * max 0 (loss i - threshold)

end
end EnergyLib.Foundations.Reliability
