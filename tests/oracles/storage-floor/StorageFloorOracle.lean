-- SPDX-License-Identifier: 0BSD
import Lean

/-! Independent core-only executable reference for the Storage Floor screen.
The integer predicate is the hundredths transcription of the already-proved
real constraints in EnergyLib.Storage.twilight_iff. This file does not import
Mathlib or pretend to replay that real theorem. -/

namespace StorageFloorOracle

abbrev Feasible (x b : Nat) : Prop :=
  300 ≤ 4 * x ∧ 200 ≤ b ∧ 400 ≤ 2 * x + b

def leastModel (x : Nat) : Nat :=
  if 400 ≤ 2 * x + 200 then 200 else 400 - 2 * x

theorem feasible_iff (x b : Nat) (hx : 75 ≤ x) :
    Feasible x b ↔ leastModel x ≤ b := by
  unfold Feasible leastModel
  split <;> omega

theorem least_feasible (x : Nat) (hx : 75 ≤ x) :
    Feasible x (leastModel x) :=
  (feasible_iff x (leastModel x) hx).mpr (Nat.le_refl _)

/-- Intentionally use enumeration rather than the runtime maximum formula. -/
def firstCapacity (x : Nat) : Option Nat :=
  (List.range 401).find? fun b => decide (Feasible x b)

def tableChecked : Bool :=
  (List.range 126).all fun i => firstCapacity (75 + i) == some (leastModel (75 + i))

section
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
/-- Kernel reduction checks that every displayed slider row equals the
symbolically proved least feasible size. -/
theorem table_checked : tableChecked = true := by decide
end

end StorageFloorOracle

def main : IO Unit := do
  for i in List.range 126 do
    let x := 75 + i
    match StorageFloorOracle.firstCapacity x with
    | some b => IO.println s!"{x},{b},{x + b}"
    | none => throw (IO.userError s!"no feasible storage at scale {x}")
