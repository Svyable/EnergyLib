-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Planning

Finite planning and cost primitives. Discount and risk assumptions must be explicit; no investment advice.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Planning

open scoped BigOperators
noncomputable section

/-- Present value of period cash flow in currency; discount factor in [0,1]. -/
def presentValue (cash discountFactor : ℝ) (period : ℕ) : ℝ :=
  cash * discountFactor ^ period

/-- Finite net present value of net cashflows. -/
def netPresentValue (n : ℕ) (cash : Fin n → ℝ) (discountFactor : ℝ) : ℝ :=
  ∑ t, presentValue (cash t) discountFactor t.val

/-- Cost per discounted kWh, positive denominator required. -/
def levelizedCost (discountedCosts discountedEnergy : ℝ) : ℝ :=
  discountedCosts / discountedEnergy

/-- Fixed plus proportional operating cost (currency). -/
def fixedVariableCost (fixed marginal energy : ℝ) : ℝ :=
  fixed + marginal * energy

/-- Cost recovery from constant energy price (currency). -/
def breakEvenRevenue (cost energy price : ℝ) : Prop :=
  cost ≤ energy * price

/-- Finite indivisible investment portfolio under capital budget. -/
def investmentFeasible (n : ℕ) (selected : Fin n → Bool) (cost : Fin n → ℝ) (budget : ℝ) : Prop :=
  (∑ i, if selected i then cost i else 0) ≤ budget

/-- Annual payment for firm kW at currency/kW-year. -/
def capacityValue (firmCapacity capacityPrice : ℝ) : ℝ :=
  firmCapacity * capacityPrice

/-- Ideal gross arbitrage margin (currency), no fixed/power/cycle cost. -/
def storageArbitrageMargin (chargedEnergy buyPrice sellPrice roundTrip : ℝ) : ℝ :=
  chargedEnergy * (sellPrice * roundTrip - buyPrice)

/-- Net expected monetary gain relative to baseline. -/
def resilienceInvestmentGain (oldExpectedLoss newExpectedLoss investmentCost : ℝ) : ℝ :=
  oldExpectedLoss - newExpectedLoss - investmentCost

/-- Finite social surplus in consistent monetary units; externally assigned cost. -/
def energyWelfare (grossBenefit operatingCost investmentCost externalCost : ℝ) : ℝ :=
  grossBenefit - operatingCost - investmentCost - externalCost

end
end EnergyLib.Foundations.Planning
