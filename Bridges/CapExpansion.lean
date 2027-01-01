-- SPDX-License-Identifier: 0BSD
module

public import Bridges.CapacityCertificate

/-!
# E070. Reusing a reserve premium certificate after capacity expansion

Compare two finite loss forecasts in the one-hour, unit-shortage-penalty model.
When the procurement cap rises, an existing budget certificate can be extended
by checking only newly accessible clipped baseline losses. The increase in the
worst optimized cost difference cannot exceed the cap increment. We identify
exactly which supports attain this bound, allowing zero-probability scenarios.
-/

@[expose] public noncomputable section

namespace EnergyLib.Reliability.CapacityCertificate

open EnergyLib.Foundations.Reliability EnergyLib.Reliability.ReserveQuantile
open MathEconLib.Probability

variable {n m : ℕ}

private theorem drop_bounds (d : FinDist (Fin n)) (x : Fin n → ℝ)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ tailExcess n d.pmf x a - tailExcess n d.pmf x b ∧
    tailExcess n d.pmf x a - tailExcess n d.pmf x b ≤ b - a :=
  normalized_drop d.pmf x d.nonneg d.sum_one hab

private theorem full_drop_iff (d : FinDist (Fin n)) (x : Fin n → ℝ)
    {a b : ℝ} (hab : a < b) :
    tailExcess n d.pmf x a - tailExcess n d.pmf x b = b - a ↔
      ∀ i, 0 < d.pmf i → b ≤ x i := by
  have hs : (∑ i, d.pmf i * (b - a)) = b - a := by
    rw [← Finset.sum_mul, d.sum_one, one_mul]
  unfold tailExcess
  rw [← Finset.sum_sub_distrib]
  constructor
  · intro h i hi
    by_contra! hlt
    have hstrict : (∑ j, (d.pmf j * max 0 (x j - a) - d.pmf j * max 0 (x j - b))) <
        ∑ j, d.pmf j * (b - a) := by
      apply Finset.sum_lt_sum
      · intro j _
        rw [← mul_sub]
        apply mul_le_mul_of_nonneg_left _ (d.nonneg j)
        rcases le_total (x j) a with hj | hj
        · rw [max_eq_left (sub_nonpos.mpr hj)]
          linarith only [hab, le_max_left (0 : ℝ) (x j - b)]
        · rw [max_eq_right (sub_nonneg.mpr hj)]
          linarith only [le_max_right (0 : ℝ) (x j - b)]
      · refine ⟨i, Finset.mem_univ _, ?_⟩
        rw [← mul_sub, max_eq_left (sub_nonpos.mpr hlt.le), sub_zero]
        exact mul_lt_mul_of_pos_left (max_lt (sub_pos.mpr hab) (by linarith only [hlt])) hi
    exact (lt_irrefl _ ((h.symm.trans_lt hstrict).trans_eq hs))
  · intro h
    refine Eq.trans ?_ hs
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (d.nonneg i).eq_or_lt with hi | hi
    · simp only [← hi, zero_mul, sub_zero]
    · rw [max_eq_right (sub_nonneg.mpr (hab.le.trans (h i hi))),
        max_eq_right (sub_nonneg.mpr (h i hi))]
      ring

private theorem zero_drop_iff (d : FinDist (Fin n)) (x : Fin n → ℝ)
    {a b : ℝ} (hab : a < b) :
    tailExcess n d.pmf x a - tailExcess n d.pmf x b = 0 ↔
      ∀ i, 0 < d.pmf i → x i ≤ a := by
  unfold tailExcess
  rw [sub_eq_zero]
  constructor
  · intro h i hi
    by_contra! hlt
    refine (ne_of_lt ?_) h.symm
    apply Finset.sum_lt_sum
    · intro j _
      exact mul_le_mul_of_nonneg_left (max_le_max le_rfl (by linarith only [hab])) (d.nonneg j)
    · refine ⟨i, Finset.mem_univ _, ?_⟩
      rw [max_eq_right (sub_nonneg.mpr hlt.le)]
      exact mul_lt_mul_of_pos_left (max_lt (sub_pos.mpr hlt) (by linarith only [hab])) hi
  · intro h
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases (d.nonneg i).eq_or_lt with hi | hi
    · simp only [← hi, zero_mul]
    · rw [max_eq_left (sub_nonpos.mpr (h i hi)),
        max_eq_left (sub_nonpos.mpr ((h i hi).trans hab.le))]

variable (d : FinDist (Fin n)) (x : Fin n → ℝ) (e : FinDist (Fin m)) (y : Fin m → ℝ)

/-- Signed expected shortage change at a common reserve level in kWh. -/
def shortageGap (r : ℝ) : ℝ := tailExcess m e.pmf y r - tailExcess n d.pmf x r

private theorem gap_le {r cap : ℝ} (hr : 0 ≤ r) (hl : r ≤ cap) :
    shortageGap d x e y r ≤ premium d x e y cap := by
  simpa only [cost, zero_mul, zero_add, shortageGap] using cost_gap_le d x e y 0 hr hl

private theorem gap_attained {cap : ℝ} (hc : 0 ≤ cap) :
    ∃ i, shortageGap d x e y (clipped x cap i) = premium d x e y cap := by
  obtain ⟨i, p, _, _, _, _, hg⟩ := common_knot d x e y hc
  refine ⟨i, ?_⟩
  unfold cost at hg
  unfold shortageGap
  linarith only [hg]

/-- The worst difference after optimization is also the running maximum
of the shortage change before optimization. -/
theorem premium_as_peak {cap : ℝ} (hc : 0 ≤ cap) :
    IsGreatest {z : ℝ | ∃ r : ℝ, 0 ≤ r ∧ r ≤ cap ∧ z = shortageGap d x e y r}
      (premium d x e y cap) := by
  obtain ⟨i, hi⟩ := gap_attained d x e y hc
  refine ⟨⟨clipped x cap i, le_min hc (le_max_left _ _), min_le_left _ _, hi.symm⟩, ?_⟩
  rintro z ⟨r, hr, hl, rfl⟩
  exact gap_le d x e y hr hl

/-- The increase in worst cost premium lies between zero and the expected
baseline shortage removed by the extra capacity. -/
theorem premium_growth {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    0 ≤ premium d x e y b - premium d x e y a ∧
    premium d x e y b - premium d x e y a ≤
      tailExcess n d.pmf x a - tailExcess n d.pmf x b := by
  obtain ⟨r, hr, hra, heq⟩ := (premium_as_peak d x e y ha).1
  obtain ⟨s, hs, hsb, heq'⟩ := (premium_as_peak d x e y (ha.trans hab)).1
  constructor
  · rw [heq]
    exact sub_nonneg.mpr (gap_le d x e y hr (hra.trans hab))
  · rcases le_total s a with h | h
    · linarith only [heq', gap_le d x e y hs h, (drop_bounds d x hab).1]
    · have hbase := gap_le d x e y ha le_rfl
      unfold shortageGap at hbase heq'
      linarith only [heq', hbase, (drop_bounds e y h).1, (drop_bounds d x hsb).1]

/-- Certify every normalized price and every optimal tie after expanding
the cap from a to b. Keep the previous certificate and test only the clipped
baseline losses newly accessible above a. -/
theorem expansion_budget_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (budget : ℝ) :
    (∀ p r s : ℝ, 0 ≤ p → p ≤ 1 → Optimal d.pmf x b p r → Optimal e.pmf y b p s →
      cost e.pmf y p s - cost d.pmf x p r ≤ budget) ↔
      premium d x e y a ≤ budget ∧
        ∀ i, a < clipped x b i → shortageGap d x e y (clipped x b i) ≤ budget := by
  have hb := ha.trans hab
  have hp := sharp_premium d x e y hb
  constructor
  · intro h
    obtain ⟨p, r, s, h₀, h₁, hr, hs, heq⟩ := hp.1
    have hbound := heq.trans_le (h p r s h₀ h₁ hr hs)
    refine ⟨(sub_nonneg.mp (premium_growth d x e y ha hab).1).trans hbound, ?_⟩
    intro i hi
    exact (gap_le d x e y (ha.trans hi.le) (min_le_left _ _)).trans hbound
  · rintro ⟨h, ht⟩ p r s h₀ h₁ hr hs
    refine le_trans (hp.2 ⟨p, r, s, h₀, h₁, hr, hs, rfl⟩) ?_
    obtain ⟨i, hi⟩ := gap_attained d x e y hb
    rw [← hi]
    rcases lt_or_ge a (clipped x b i) with hlt | hle
    · exact ht i hlt
    · exact (gap_le d x e y (le_min hb (le_max_left _ _)) hle).trans h

/-- An extra kWh increases the worst cost premium by at most one penalty unit. -/
theorem premium_growth_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    premium d x e y b - premium d x e y a ≤ b - a :=
  (premium_growth d x e y ha hab).2.trans (drop_bounds d x hab).2

/-- Full sensitivity occurs exactly when every positive-weight baseline
loss reaches the new cap and the old cap covers every positive-weight
replacement loss. The expansion must be strict for necessity. -/
theorem full_growth_iff {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    premium d x e y b - premium d x e y a = b - a ↔
      (∀ i, 0 < d.pmf i → b ≤ x i) ∧ (∀ j, 0 < e.pmf j → y j ≤ a) := by
  constructor
  · intro h
    have hd : tailExcess n d.pmf x a - tailExcess n d.pmf x b = b - a :=
      le_antisymm (drop_bounds d x hab.le).2
        (h.symm.trans_le (premium_growth d x e y ha hab.le).2)
    refine ⟨(full_drop_iff d x hab).mp hd, (zero_drop_iff e y hab).mp ?_⟩
    obtain ⟨s, hs, hsb, heq⟩ := (premium_as_peak d x e y (ha.trans hab.le)).1
    have hsa : a ≤ s := by
      by_contra! hs'
      linarith only [hab, h, heq, gap_le d x e y hs hs'.le]
    have hbase := gap_le d x e y ha le_rfl
    unfold shortageGap at hbase heq
    have hsb' : s = b := by
      linarith only [hbase, heq, h, hsb, (drop_bounds d x hsa).2, (drop_bounds e y hsa).1]
    subst s
    linarith only [hbase, heq, h, hd, (drop_bounds e y hab.le).1]
  · rintro ⟨hd, he⟩
    obtain ⟨r, hr, hra, heq⟩ := (premium_as_peak d x e y ha).1
    have hb := gap_le d x e y (ha.trans hab.le) le_rfl
    unfold shortageGap at hb heq
    refine le_antisymm (premium_growth_le d x e y ha hab.le) ?_
    linarith only [hb, heq, (full_drop_iff d x (hra.trans_lt hab)).mpr hd,
      (zero_drop_iff e y hab).mpr he, (drop_bounds e y hra).2]

/-- A tight family at every pair of distinct nonnegative caps, including zero. -/
theorem binding_growth (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    premium d (fun _ => b) e (fun _ => a) b -
      premium d (fun _ => b) e (fun _ => a) a = b - a :=
  (full_growth_iff d (fun _ => b) e (fun _ => a) ha hab).mpr
    ⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩

end EnergyLib.Reliability.CapacityCertificate
