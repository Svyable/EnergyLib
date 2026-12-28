-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Planning
public import EnergyLib.Foundations.Efficiency

/-!
# One-cycle storage bids (E098)

Energy is metered on purchase. Prices are signed currency per energy unit.
The cap is an externally supplied feasible input limit. No fixed or cycling costs.
-/
@[expose] public section
namespace EnergyLib.Storage.Bids
open EnergyLib.Foundations.Planning EnergyLib.Foundations.Efficiency

variable {q c b s r : ℝ}

/-- The price test requires a strictly positive purchase. -/
theorem break_even (hq : 0 < q) :
    0 ≤ storageArbitrageMargin q b s r ↔ b ≤ s * r := by
  rw [storageArbitrageMargin, mul_nonneg_iff_of_pos_left hq, sub_nonneg]

/-- Lost margin splits into unused profitable capacity and loss on purchased units. -/
theorem gap (c q b s r : ℝ) :
    c * max (s*r-b) 0 - storageArbitrageMargin q b s r =
      (c-q) * max (s*r-b) 0 + q * max (b-s*r) 0 := by
  unfold storageArbitrageMargin
  rcases le_total b (s*r) with h | h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    ring
  · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
    ring

/-- Maximum gross margin, attained even at zero capacity or a zero spread. -/
theorem best (hc : 0 ≤ c) (b s r : ℝ) :
    IsGreatest ((fun x => storageArbitrageMargin x b s r) '' Set.Icc 0 c)
      (c * max (s*r-b) 0) := by
  constructor
  · rcases le_total b (s*r) with h | h
    · exact ⟨c, ⟨hc, le_rfl⟩, by simp only [storageArbitrageMargin, max_eq_left (sub_nonneg.mpr h)]⟩
    · exact ⟨0, ⟨le_rfl, hc⟩, by simp [storageArbitrageMargin, max_eq_right (sub_nonpos.mpr h)]⟩
  · rintro _ ⟨x, hx, rfl⟩
    apply sub_nonneg.mp
    rw [gap]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hx.2) (le_max_right _ _))
      (mul_nonneg hx.1 (le_max_right _ _))

/-- All maximizers, with both constraints slack allowed at the tie. -/
theorem optimal_iff (hq : q ∈ Set.Icc 0 c) :
    IsMaxOn (fun x => storageArbitrageMargin x b s r) (Set.Icc 0 c) q ↔
      (b < s*r → q = c) ∧ (s*r < b → q = 0) := by
  constructor
  · intro h
    have hc := h (show c ∈ Set.Icc 0 c from ⟨hq.1.trans hq.2, le_rfl⟩)
    have hz := h (show (0 : ℝ) ∈ Set.Icc 0 c from ⟨le_rfl, hq.1.trans hq.2⟩)
    unfold storageArbitrageMargin at hc hz
    exact ⟨fun hp => le_antisymm hq.2 (le_of_mul_le_mul_right hc (sub_pos.mpr hp)),
      fun hp => le_antisymm (le_of_not_gt fun h => (mul_lt_mul_of_neg_right h (sub_neg.mpr hp)).not_ge hz) hq.1⟩
  · rintro ⟨up, down⟩ x hx
    unfold storageArbitrageMargin
    rcases lt_trichotomy b (s*r) with h | h | h
    · rw [up h]
      exact mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr h.le)
    · simp [h]
    · rw [down h]
      exact mul_le_mul_of_nonpos_right hx.1 (sub_nonpos.mpr h.le)

/-- A positive quoted spread can lose money after conversion losses. -/
theorem quoted_spread_loss :
    storageArbitrageMargin 100 85 100 (roundTripEfficiency (9/10) (9/10)) = -400 := by
  norm_num [storageArbitrageMargin, roundTripEfficiency]

theorem zero_purchase :
    0 ≤ storageArbitrageMargin 0 85 100 (81/100) ∧ ¬ (85 : ℝ) ≤ 100 * (81/100) := by
  norm_num [storageArbitrageMargin]
end EnergyLib.Storage.Bids
