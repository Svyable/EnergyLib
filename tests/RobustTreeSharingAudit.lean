-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Planning.RobustTreeSharing
public import Mathlib.Algebra.BigOperators.Fin

/-! Three sites in a path, unit prices, and at most one of two adjacent
shared objects shocked. A static design needs cost two, while adaptive
per-scenario cost never exceeds one. -/

@[expose] public section

open Finset
open scoped BigOperators
namespace EnergyLib.SliceBound.RobustExample
noncomputable section

def left (i : Fin 2) : Fin 3 := i.castSucc
def right (i : Fin 2) : Fin 3 := i.succ
def sites (i : Fin 2) : Finset (Fin 3) := {left i, right i}
def bill (k i : Fin 2) : ℝ := if i = k then 1 else 0

theorem split_iff_cross (i : Fin 2) (A : Set (Fin 3)) :
    Splits (sites i) A ↔ Crosses left right A i := by
  classical
  constructor
  · rintro ⟨⟨u, hu, huA⟩, v, hv, hvA⟩
    simp only [sites, Finset.mem_insert, Finset.mem_singleton] at hu hv
    unfold Crosses
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> tauto
  · intro h
    by_cases hl : left i ∈ A
    · exact ⟨⟨left i, by simp [sites], hl⟩,
        right i, by simp [sites], h.mp hl⟩
    · have hr : right i ∈ A := by
        by_contra hn
        exact hl (h.mpr hn)
      exact ⟨⟨right i, by simp [sites], hr⟩, left i, by simp [sites], hl⟩

/-- Given which shock occurred, put one unit on just that edge. -/
theorem adaptive_feasible (k : Fin 2) :
    CutFeasible left right (bill k) sites (bill k) := by
  intro A
  classical
  simp only [cutCapacity, cutDemand, split_iff_cross]
  exact le_rfl

theorem adaptive_cost (k : Fin 2) : ∑ i, bill k i = 1 := by
  classical
  simp [bill]

theorem static_feasible :
    ∀ k : Fin 2, CutFeasible left right (fun _ => 1) sites (bill k) := by
  intro k A
  classical
  refine (adaptive_feasible k A).trans ?_
  unfold cutCapacity
  apply Finset.sum_le_sum
  intro i _
  split_ifs with hi
  · unfold bill
    split_ifs <;> norm_num
  · exact le_rfl

/-- The two singleton cuts certify the independent unit requirements. -/
theorem static_cost_ge_two (c : Fin 2 → ℝ)
    (h : ∀ k : Fin 2, CutFeasible left right c sites (bill k)) :
    2 ≤ ∑ i, c i := by
  have h0 := h 0 ({0} : Set (Fin 3))
  have h1 := h 1 ({2} : Set (Fin 3))
  classical
  simp only [cutDemand, cutCapacity, split_iff_cross, Fin.sum_univ_two,
    Crosses, left, right, bill] at h0 h1
  norm_num at h0 h1
  rw [Fin.sum_univ_two]
  linarith

theorem static_cost : ∑ _ : Fin 2, (1 : ℝ) = 2 := by simp

end
end EnergyLib.SliceBound.RobustExample
