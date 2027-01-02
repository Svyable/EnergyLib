-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.SpillCapacity
public import Mathlib.Tactic.Linarith

/-!
# A common initial charge across all allowed storage profiles

Extracted without changing the theorem or proof from EnergyLib #46 at
`1d4da24376e2265e9cbc30a1a141bb8e619f7550`. A separate module preserves
existing content-bound spill and renewable-storage replay receipts.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

/-- A fleet planner commits one initial charge across all scenarios. The minimum
startup requirement comes from prefixes, while hardware must cover all drawdowns.
Spill decisions may depend on the scenario. No finiteness assumption is needed. -/
theorem shared_start_iff {S : Type*} (net : S → ℕ → ℝ)
    (n : ℕ) (reserve capacity budget : ℝ) :
    (∃ initial ≤ budget, ∀ s, ∃ spill state,
      SpillFeasible n reserve capacity initial (net s) spill state) ↔
      (∀ s, reserve + maxDrawdown (net s) n ≤ capacity) ∧
      (∀ s, ∀ j ≤ n, reserve ≤ budget + cumEnergy (net s) j) := by
  constructor
  · rintro ⟨initial, hi, plans⟩
    constructor
    · intro s
      exact (spill_capacity_iff n reserve capacity (net s)).mp ⟨initial, plans s⟩
    · intro s j hj
      have h := ((spill_fixed_initial_iff n reserve capacity initial (net s)).mp
        (plans s)).2.1 j hj
      linarith only [hi, h]
  · rintro ⟨hc, hb⟩
    refine ⟨min budget capacity, min_le_left _ _, fun s => ?_⟩
    obtain ⟨initial, plan⟩ := (spill_capacity_iff n reserve capacity (net s)).mpr (hc s)
    obtain ⟨hi, hp, hd⟩ :=
      (spill_fixed_initial_iff n reserve capacity initial (net s)).mp plan
    apply (spill_fixed_initial_iff n reserve capacity _ (net s)).mpr
    refine ⟨min_le_right _ _, ?_, hd⟩
    intro j hj
    rcases le_total budget capacity with h | h
    · rw [min_eq_left h]
      exact hb s j hj
    · rw [min_eq_right h]
      linarith only [hi, hp j hj]

end
end EnergyLib.Storage
