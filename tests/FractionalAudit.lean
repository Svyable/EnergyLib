-- SPDX-License-Identifier: 0BSD
import EnergyLib.Grid.Fractional

/-!
One corridor from a surplus at false to a load at true. A single event
adds 2x kW to the load and removes 2x kW from the corridor. Half an event
requires 3 kW of local capacity. Zero shortage is required.
-/

namespace FractionalExample

open EnergyLib.Grid EnergyLib.Grid.Fractional

noncomputable section

def d (i : Bool) : ℝ := if i then 5 else -10
def arc (w : ℝ) (i j : Bool) : ℝ := if !i && j then w else 0
def shock (_ : Unit) (i : Bool) : ℝ := if i then 2 else 0
def loss (_ : Unit) := arc 2

private theorem safe (x : Unit → ℝ) (hx : Allowed 0 (1/2) x) :
    Box (rating (arc 4) loss x) (arc 3) := by
  have hx' : x () ≤ 1/2 := by simpa using hx.2
  constructor
  · intro i j
    change (0 : ℝ) ≤ arc 3 i j
    cases i <;> cases j <;> norm_num [arc]
  · intro i j
    change arc 3 i j ≤ rating (arc 4) loss x i j
    cases i <;> cases j <;>
      norm_num [rating, Contingencies.postC, loss, arc]
    linarith only [hx']

theorem corridor : capacityFloor 0 (1/2) d (arc 4) shock loss 0 = 3 := by
  have hc : ∀ x, Allowed 0 (1/2) x → 0 ≤ rating (arc 4) loss x :=
    fun x hx => (safe x hx).1.trans (safe x hx).2
  have h := least_capacity (d := d) (shock := shock) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num) hc (limit := 0) le_rfl
  apply le_antisymm
  · apply h.2
    refine ⟨by norm_num, fun x hx => ⟨arc 3, safe x hx, le_of_eq ?_⟩⟩
    have hx' : x () ≤ 1/2 := by simpa using hx.2
    rw [excess_zero_iff]
    intro i
    cases i <;> norm_num [EnergyLib.Grid.residual, need, Contingencies.postD, shock, d, arc,
      Fintype.sum_bool]
    linarith only [hx']
  · let x : Unit → ℝ := fun _ => 1/2
    have hx : Allowed 0 (1/2) x := by norm_num [Allowed, x]
    obtain ⟨f, hf, hu⟩ := h.1.2 x hx
    have hn := (excess_zero_iff _ _ _).mp (le_antisymm hu (excess_nonneg _ _ _)) true
    have hf1 : 0 ≤ f true false := hf.1 true false
    have hf2 : f false true ≤ rating (arc 4) loss x false true := hf.2 false true
    norm_num [EnergyLib.Grid.residual, need, Contingencies.postD, shock, d, x,
      Fintype.sum_bool] at hn
    norm_num [rating, Contingencies.postC, loss, arc, x] at hf2
    linarith only [hn, hf1, hf2]

end
end FractionalExample

#print axioms FractionalExample.corridor
