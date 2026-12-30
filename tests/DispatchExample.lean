-- SPDX-License-Identifier: 0BSD
module

import EnergyLib.Grid.IntegerWitness

-- Flattened in time-major order, with regions in input order. Units are kWh.
namespace DispatchExample
open EnergyLib.Grid.IntegerWitness

def need : Fin 4 → ℤ := ![-8, 0, 0, 8]
def capacity : Fin 4 → Fin 4 → ℤ :=
  ![![0, 8, 3, 0],
    ![0, 0, 0, 2],
    ![0, 0, 0, 8],
    ![0, 0, 0, 0]]
def flow : Fin 4 → Fin 4 → ℤ :=
  ![![0, 2, 3, 0],
    ![0, 0, 0, 2],
    ![0, 0, 0, 3],
    ![0, 0, 0, 0]]
def cut : Finset (Fin 4) := {2, 3}

set_option maxHeartbeats 4000000 in
theorem witness : Valid need capacity flow cut 3 := by decide +kernel

#check sound witness
end DispatchExample
#print axioms DispatchExample.witness
