-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Dependence.Examples

/-!
# Adequacy tests that hold for every dependence

The library scores a finite list of scenarios by loss-of-load weight, expected
unserved energy and a risk budget. Here the scenarios are all pairs of wind and
solar outcomes and their joint weights are unknown. Each test reduces to one
cut or one split of demand.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset EnergyLib.Foundations.Reliability

variable {m n : ℕ}

/-- List a table of pairs as scenarios. -/
def scenario (f : Fin m → Fin n → ℝ) (k : Fin (m * n)) : ℝ :=
  f (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem sum_scenario (f : Fin m → Fin n → ℝ) : ∑ k, scenario f k = ∑ i, ∑ j, f i j := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv finProdFinEquiv.symm _ _ fun _ => rfl

theorem shortage_pos_iff (D x y : ℝ) : 0 < shortage D x y ↔ x + y < D := by
  rw [shortage_eq, lt_max_iff]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · linarith
  · exact fun h => .inr (by linarith)

theorem lossOfLoad_scenario (P : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (s : Fin n → ℝ) (D : ℝ) :
    lossOfLoadWeight (m * n) (scenario P) (scenario fun i j => shortage D (w i) (s j)) =
      eventMass P (Short w s D) := by
  rw [eventMass, ← sum_scenario]
  refine sum_congr rfl fun k _ => ?_
  simp only [scenario, shortage_pos_iff]

theorem eue_scenario (P : Fin m → Fin n → ℝ) (w : Fin m → ℝ) (s : Fin n → ℝ) (D : ℝ) :
    scenarioEUE (m * n) (scenario P) (scenario fun i j => shortage D (w i) (s j)) =
      expectedShortage P w s D := by
  rw [expectedShortage, ← sum_scenario]
  rfl

variable {a : Fin m → ℝ} {b : Fin n → ℝ}

/-- **Loss of load within `ε` for every dependence**, decided by one wind level. -/
theorem lossOfLoad_robust_iff [NeZero m] (ha : Masses a) (hb : Masses b) (w : Fin m → ℝ)
    (s : Fin n → ℝ) (D : ℝ) {ε : ℝ} (hε : ε < 1) :
    (∀ P, Joint a b P →
      lossOfLoadWeight (m * n) (scenario P) (scenario fun i j => shortage D (w i) (s j)) ≤ ε) ↔
      ∃ i, cut a b w (Short w s D) i ≤ ε := by
  simp_rw [lossOfLoad_scenario]
  exact robust_iff ha hb (downward_short w s D) hε

/-- **A risk budget met for every dependence**, decided by one split of demand. -/
theorem riskBudget_robust_iff (ha : Masses a) (hb : Masses b) (w : Fin m → ℝ) (s : Fin n → ℝ)
    (D limit : ℝ) :
    (∀ P, Joint a b P → riskBudget (m * n) (scenario P)
      (scenario fun i j => shortage D (w i) (s j)) limit) ↔
      ∃ t, splitShortage a b w s D t ≤ limit := by
  unfold riskBudget
  simp_rw [eue_scenario]
  constructor
  · intro h
    obtain ⟨P, t, hP, he, -⟩ := shortage_duality ha hb w s D
    exact ⟨t, he ▸ h P hP⟩
  · exact fun ⟨t, ht⟩ P hP => (expectedShortage_le_split hP w s D t).trans ht

end EnergyLib.Reliability.Dependence
