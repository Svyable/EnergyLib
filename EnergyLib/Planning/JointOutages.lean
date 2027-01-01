-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.JointGrid
import Mathlib.Tactic

/-!
# A shared afternoon followed by two possible outages

The data are synthetic. A 5% line loss, 90% charge and discharge factors
and 99% overnight retention are deliberately separate. Night 1 loses the
line. Night 2 loses the battery, has half yield and a derated line.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Planning.Corridor.Example

open EnergyLib.Foundations.StorageOperations EnergyLib.Foundations.Transmission

def price : Prices := ⟨3,2,1⟩

def history (n : Fin 3) : History (Fin 3) where
  parent := 0
  yieldFactor := if n = 0 then 1 else if n = 1 then 1/4 else 1/2
  lineUp := if n = 0 then 1 else if n = 1 then 0 else 3/4
  efficiency := 19/20
  batteryUp := if n = 2 then 0 else 1
  chargeRate := 2
  dischargeRate := 1
  chargeEff := 9/10
  dischargeEff := 9/10
  retention := if n = 0 then 0 else 99/100
  demand := if n = 0 then 8/5 else if n = 1 then 24057/5000 else 19/4
  reserve := 0

def plan : Decision (Fin 3) → ℝ
  | .inl i => ![10,27/5,8] i
  | .inr (n,j) =>
    if n = 0 then ![8,6,0,27/5] j
    else if n = 1 then ![0,0,24057/5000,0] j
    else ![5,0,0,0] j

set_option maxHeartbeats 800000 in
theorem plan_feasible : feasible history plan := by
  constructor
  · rintro (i | ⟨n,j⟩)
    · fin_cases i <;> norm_num [plan]
    · fin_cases n <;> fin_cases j <;> norm_num [plan]
  · intro n
    fin_cases n <;> norm_num [operates, history, plan, deliveredTransfer,
      storageStep, storedIncrement]

set_option maxHeartbeats 800000 in
theorem forced_ratings (x : Decision (Fin 3) → ℝ) (hx : feasible history x) :
    10 ≤ x (.inl 0) ∧ 27/5 ≤ x (.inl 1) ∧ 8 ≤ x (.inl 2) := by
  have a := hx.2 0
  have b := hx.2 1
  have c := hx.2 2
  norm_num [operates, history, deliveredTransfer, storageStep, storedIncrement] at a b c
  have stock : 27/5 ≤ x (.inr (0,3)) := by
    linarith only [b,hx.1 (.inr (1,1)),hx.1 (.inr (1,3))]
  refine ⟨?_,?_,?_⟩
  · linarith only [c,hx.1 (.inr (2,1))]
  · linarith only [a,stock]
  · linarith only [a,stock,hx.1 (.inr (0,2))]

/-- Exact cost from the physical constraints without expanding the projection. -/
theorem outage_minimum : minimum price history = some (244/5) := by
  apply (attained_iff price history (by norm_num [price]) (by norm_num [price])
    (by norm_num [price]) _).mpr
  refine ⟨⟨plan,plan_feasible,by norm_num [cost,price,plan]⟩,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have b := forced_ratings x hx
  simp only [cost,price]
  linarith only [b]

end EnergyLib.Planning.Corridor.Example
end
