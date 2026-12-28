-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Reliability

/-!
# Firm retirement under simultaneous adequacy constraints (E065)

All quantities are kW. Each row supplies its own available replacement and demand.
No independence or probability assumptions. The physical interpretation uses
nonnegative inputs. The algebra works for arbitrary real data.
-/

@[expose] public section

namespace EnergyLib.Reliability

open EnergyLib.Foundations.Reliability

theorem retirement_iff (f r d x : ℝ) :
    firmRetirementFeasible f r d x ↔ 0 ≤ r ∧ r ≤ min f (f + x - d) := by
  unfold firmRetirementFeasible
  rw [le_min_iff]
  constructor
  · rintro ⟨h, k, l⟩
    exact ⟨h, k, by linarith⟩
  · rintro ⟨h, k, l⟩
    exact ⟨h, k, by linarith⟩

theorem retirement_exists (f d x : ℝ) :
    (∃ r, firmRetirementFeasible f r d x) ↔ 0 ≤ min f (f + x - d) := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h, k⟩ := (retirement_iff ..).mp hr
    exact h.trans k
  · intro h
    exact ⟨_, (retirement_iff ..).mpr ⟨h, le_rfl⟩⟩

theorem retirement_greatest (f d x : ℝ) (h : 0 ≤ min f (f + x - d)) :
    IsGreatest {r | firmRetirementFeasible f r d x} (min f (f + x - d)) := by
  refine ⟨(retirement_iff ..).mpr ⟨h, le_rfl⟩, ?_⟩
  intro r hr
  exact ((retirement_iff ..).mp hr).2

theorem deficit_example : ¬ ∃ r, firmRetirementFeasible 4 r 6 1 := by
  rw [retirement_exists, le_min_iff]
  norm_num

variable {n : ℕ} [NeZero n]

/-- Signed upper endpoint. A negative value reports an existing deficit. -/
noncomputable def ceilingKW (f : ℝ) (d x : Fin n → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => min f (f + x i - d i))

theorem robust_iff (f r : ℝ) (d x : Fin n → ℝ) :
    (0 ≤ r ∧ r ≤ f ∧ adequateInAllScenarios n (fun i => f - r + x i) d) ↔
      0 ≤ r ∧ r ≤ ceilingKW f d x := by
  unfold ceilingKW adequateInAllScenarios
  rw [Finset.le_inf'_iff]
  constructor
  · rintro ⟨h, k, l⟩
    exact ⟨h, fun i _ => ((retirement_iff f r (d i) (x i)).mp ⟨h, k, l i⟩).2⟩
  · rintro ⟨h, k⟩
    have row (i : Fin n) := (retirement_iff f r (d i) (x i)).mpr
      ⟨h, k i (Finset.mem_univ i)⟩
    exact ⟨h, (row 0).2.1, fun i => (row i).2.2⟩

theorem robust_greatest (f : ℝ) (d x : Fin n → ℝ) (h : 0 ≤ ceilingKW f d x) :
    IsGreatest {r | 0 ≤ r ∧ r ≤ f ∧
      adequateInAllScenarios n (fun i => f - r + x i) d} (ceilingKW f d x) := by
  refine ⟨(robust_iff f _ d x).mpr ⟨h, le_rfl⟩, ?_⟩
  intro r hr
  exact ((robust_iff f r d x).mp hr).2

end EnergyLib.Reliability
