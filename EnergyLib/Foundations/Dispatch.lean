-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Tactic

/-!
# Dispatch

Finite dispatch and cost primitives; power kW, energy kWh, prices currency/kWh. Feasibility predicates are not optimization solvers.
These are definitions, not claims of verified engineering performance. Follow-up theorems are
tracked in the community task catalog.
-/

@[expose] public section

namespace EnergyLib.Foundations.Dispatch

open scoped BigOperators
noncomputable section

/-- Total dispatch kW across sources. -/
def generationTotal (n : ℕ) (generation : Fin n → ℝ) : ℝ :=
  ∑ i, generation i

/-- Instantaneous power balance in kW. -/
def balance (supply discharge imports demand charge exports : ℝ) : Prop :=
  supply + discharge + imports = demand + charge + exports

/-- Generator operating interval (kW). -/
def generatorFeasible (minimum maximum output : ℝ) : Prop :=
  minimum ≤ output ∧ output ≤ maximum

/-- Power transition with distinct up/down bounds (kW per interval). -/
def rampFeasible (before after up down : ℝ) : Prop :=
  after - before ≤ up ∧ before - after ≤ down

/-- Linear operating cost in currency from kW, currency/kWh, hours. -/
def dispatchCost (n : ℕ) (generation marginalCost : Fin n → ℝ) (hours : ℝ) : ℝ :=
  ∑ i, generation i * marginalCost i * hours

/-- Fees for off-to-on commitment transitions (currency). -/
def startupCost (n : ℕ) (before after : Fin n → Bool) (fee : Fin n → ℝ) : ℝ :=
  ∑ i, if before i = false ∧ after i = true then fee i else 0

/-- Grid purchase of kWh at currency/kWh. -/
def importCost (imported price : ℝ) : ℝ :=
  imported * price

/-- Net trading cost (currency) allowing revenue from export. -/
def netTradeCost (imported exported buyPrice sellPrice : ℝ) : ℝ :=
  imported * buyPrice - exported * sellPrice

/-- Power balance with bounded voluntary curtailment and unmet load. -/
def flexibleBalance (renewable thermal load shed curtail : ℝ) : Prop :=
  renewable - curtail + thermal = load - shed ∧ 0 ≤ shed ∧ shed ≤ load ∧ 0 ≤ curtail ∧ curtail ≤ renewable

/-- Cost saving from shifting kWh from high-price to low-price source. -/
def meritExchange (low high shift : ℝ) : ℝ :=
  (high - low) * shift

end
end EnergyLib.Foundations.Dispatch
