-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Reliability
public import EnergyLib.Foundations.DemandSupply

/-!
# E066. Procuring one reserve block across alternative scenarios

Demand, availability before loss, contingency loss and callable reserve are kW.
For interpretation use nonnegative data and loss at most availability. The
algebraic ordering results do not require these restrictions. Reserve is
fully deliverable in every row. No duration or network model is assumed.
-/

@[expose] public section
namespace EnergyLib.Foundations.Reliability

open EnergyLib.Foundations.DemandSupply

theorem reserve_zero (d a : ℝ) :
    reserveRequirement d a 0 = powerShortfall d a := by
  simp only [reserveRequirement, powerShortfall, netDemand, add_zero]

theorem reserve_mono (d a : ℝ) : Monotone (reserveRequirement d a) := by
  intro c b h
  unfold reserveRequirement
  exact max_le_max le_rfl (by linarith)

/-- Existing surplus absorbs the first part of the loss. -/
theorem reserve_split (d a c : ℝ) (hc : 0 ≤ c) :
    reserveRequirement d a c =
      powerShortfall d a + powerShortfall c (powerSurplus d a) := by
  unfold reserveRequirement powerShortfall powerSurplus netDemand
  rcases le_total d a with h | h
  · rw [max_eq_left (sub_nonpos.mpr h), max_eq_right (sub_nonneg.mpr h), zero_add]
    congr 1
    ring
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_left (sub_nonpos.mpr h),
      sub_zero, max_eq_right hc, max_eq_right (by linarith : 0 ≤ d + c - a)]
    ring

theorem reserve_covers_iff (d a c r : ℝ) :
    reserveRequirement d a c ≤ r ↔ 0 ≤ r ∧ d ≤ a - c + r := by
  rw [reserveRequirement, max_le_iff]
  constructor <;> rintro ⟨h, k⟩ <;> exact ⟨h, by linarith⟩

variable {n : ℕ} [NeZero n] (d a c : Fin n → ℝ)

/-- Least common procurement, with alternative scenarios evaluated jointly. -/
noncomputable def peakReserve : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => reserveRequirement (d i) (a i) (c i))

theorem peakReserve_le_iff (r : ℝ) :
    peakReserve d a c ≤ r ↔
      0 ≤ r ∧ adequateInAllScenarios n (fun i => a i - c i + r) d := by
  unfold peakReserve adequateInAllScenarios
  rw [Finset.sup'_le_iff]
  constructor
  · intro h
    have row (i : Fin n) := (reserve_covers_iff ..).mp (h i (Finset.mem_univ i))
    exact ⟨(row 0).1, fun i => (row i).2⟩
  · rintro ⟨h, k⟩ i _
    exact (reserve_covers_iff ..).mpr ⟨h, k i⟩

theorem peakReserve_least :
    IsLeast {r | 0 ≤ r ∧ adequateInAllScenarios n (fun i => a i - c i + r) d}
      (peakReserve d a c) := by
  refine ⟨(peakReserve_le_iff d a c _).mp le_rfl, ?_⟩
  intro r hr
  exact (peakReserve_le_iff d a c r).mpr hr

/-- A uniform bound on additional loss bounds the increase in procurement. -/
theorem peakReserve_stability (b : Fin n → ℝ) (ε : ℝ) (he : 0 ≤ ε)
    (h : ∀ i, b i ≤ c i + ε) :
    peakReserve d a b ≤ peakReserve d a c + ε := by
  obtain ⟨hn, ha⟩ := (peakReserve_le_iff d a c _).mp le_rfl
  refine (peakReserve_le_iff d a b _).mpr ⟨add_nonneg hn he, ?_⟩
  intro i
  linarith [ha i, h i]

theorem reserve_example :
    reserveRequirement 100 110 25 = 15 ∧ reserveRequirement 100 110 30 = 20 := by
  norm_num [reserveRequirement, max_def]

theorem negative_loss_breaks_split :
    reserveRequirement 110 100 (-5) ≠
      powerShortfall 110 100 + powerShortfall (-5) (powerSurplus 110 100) := by
  norm_num [reserveRequirement, powerShortfall, powerSurplus, netDemand, max_def]

end EnergyLib.Foundations.Reliability
