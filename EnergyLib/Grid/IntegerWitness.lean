-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.Frontier

/-!
# Integer witnesses for the real dispatch problem

An external solver supplies a flow, cut and proposed optimum. Only the
integer inequalities and two equalities in Valid need to be checked.
The lower bound covers all real dispatches, even fractional transfers.
-/

@[expose] public section
namespace EnergyLib.Grid.IntegerWitness

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Exact, finite arithmetic for an untrusted solver's claim at threshold zero. -/
abbrev Valid (d : ι → ℤ) (C f : ι → ι → ℤ) (S : Finset ι) (value : ℤ) : Prop :=
  (∀ i j, 0 ≤ f i j ∧ f i j ≤ C i j) ∧
  (∑ i, max 0 (d i + ∑ j, (f i j - f j i))) = value ∧
  (∑ i ∈ S, d i) - (∑ i ∈ S, ∑ j ∈ univ \ S, C j i) = value

/-- Rechecking integer data suffices for optimality over the reals. -/
theorem sound {d : ι → ℤ} {C f : ι → ι → ℤ} {S : Finset ι} {value : ℤ}
    (h : Valid d C f S value) :
    Box (fun i j => (C i j : ℝ)) (fun i j => (f i j : ℝ)) ∧
    excess (fun i => (d i : ℝ)) (fun i j => (f i j : ℝ)) 0 = (value : ℝ) ∧
    ∀ g, Box (fun i j => (C i j : ℝ)) g →
      (value : ℝ) ≤ excess (fun i => (d i : ℝ)) g 0 := by
  obtain ⟨hb, hp, hd⟩ := h
  have hf : Box (fun i j => (C i j : ℝ)) (fun i j => (f i j : ℝ)) := by
    constructor
    · intro i j
      change (0 : ℝ) ≤ (f i j : ℝ)
      exact_mod_cast (hb i j).1
    · intro i j
      change (f i j : ℝ) ≤ (C i j : ℝ)
      exact_mod_cast (hb i j).2
  have lower : gap (fun i => (d i : ℝ)) (fun i j => (C i j : ℝ)) 0 S = (value : ℝ) := by
    simp only [gap, incoming, sub_zero]
    exact_mod_cast hd
  refine ⟨hf, ?_, fun g hg => lower.ge.trans (gap_le_excess _ hg 0 S)⟩
  simp only [excess, residual, sub_zero]
  exact_mod_cast hp

end EnergyLib.Grid.IntegerWitness
