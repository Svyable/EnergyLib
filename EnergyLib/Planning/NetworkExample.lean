-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.NetworkCertificate
public import EnergyLib.Foundations.StorageOperations
import Mathlib.Tactic

/-!
# Synthetic west-to-east storage certificate

One generating hour in the west, one directional line, charging in the
east and a later eastern load. Nonnegative activities in kWh are generated,
sent, charged and withdrawn from the cell before discharge losses.
A one-hour build buys plant kW, line kW and battery kWh. The battery must
fit the charged energy plus permanent capacity lost to charging throughput.
The illustrative fade coefficient is a synthetic input, not field data.
-/

@[expose] public section
noncomputable section
namespace EnergyLib.Planning.Network.Example

open EnergyLib.Foundations.Transmission EnergyLib.Foundations.StorageOperations

def grid : Model (Fin 4) (Fin 3) (Fin 3) (Fin 4) where
  net := [(0,0,1), (0,1,-1), (1,1,deliveredTransfer 1 (19/20)), (1,2,-1),
    (2,2,storageStep (storedIncrement 1 0 (9/10) (9/10)) (99/100) 0),
    (2,3,-1), (3,3,deliveredTransfer 1 (9/10))]
  use := [(0,0,1), (1,1,1), (2,2,9/10), (2,2,9/100000)]
  rating := [(0,0,1), (1,1,1), (2,2,1)]
  demand := ![0,0,0,152361/2000]
  capital := ![3,3/2,2]
  operating := ![1,1/5,21882/100000,9/10]

def build : Fin 3 → ℝ := ![100,100,1710171/20000]
def dispatch : Fin 4 → ℝ := ![100,100,95,16929/200]
def energyPrice : Fin 4 → ℝ := ![4,6,9,11]
def capacityPrice : Fin 3 → ℝ := ![3,3/2,2]

set_option maxHeartbeats 1200000 in
theorem schedule : feasible grid build dispatch := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [grid, build, dispatch, forward, deposit, deliveredTransfer,
      storageStep, storedIncrement]

set_option maxHeartbeats 1200000 in
theorem prices : priced grid energyPrice capacityPrice := by
  refine ⟨?_,?_,?_,?_⟩ <;> intro i <;> fin_cases i <;>
    norm_num [grid, energyPrice, capacityPrice, backward, deposit, deliveredTransfer,
      storageStep, storedIncrement]

theorem minimum :
    IsLeast {z | ∃ y g, feasible grid y g ∧ bill grid y g = z} (1675971/2000) := by
  have primal : bill grid build dispatch = 1675971/2000 := by
    norm_num [bill, dot, grid, build, dispatch, Fin.sum_univ_succ]
  have dual : dot energyPrice grid.demand = 1675971/2000 := by
    norm_num [dot, grid, energyPrice, Fin.sum_univ_succ]
  rw [← primal]
  exact optimal grid schedule prices (primal.trans dual.symm)

end EnergyLib.Planning.Network.Example
end
