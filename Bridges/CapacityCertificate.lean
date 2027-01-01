-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.ReserveQuantile
public import MathEconLib.Probability.FinDist.ShortfallSlack

/-!
# E070. Exact cost of changing a reserve forecast under a capacity limit

Fix an upper procurement limit. The baseline and replacement forecasts may have
different scenario spaces. At each common unit price, both planners optimize
separately. The greatest increase in optimized cost equals the change in residual
shortage at the limit plus the shortfall slack of two clipped, negated loss laws.
The first term can be negative. At a worst price the planners share an optimizer.

Use one hour, unit penalty per unserved kWh and prices in units of that penalty.
There is no network or intertemporal dispatch here. The finite shortfall results
are due to Jingyuan Li and Sven Hardy Benson in MathEconLib (Apache-2.0).
-/

@[expose] public noncomputable section

namespace EnergyLib.Reliability.CapacityCertificate

open EnergyLib.Foundations.Reliability EnergyLib.Reliability.ReserveQuantile
open MathEconLib.Probability

variable {n m : ℕ}

/-- Loss that reserve can actually cover, in kWh. -/
def clipped (x : Fin n → ℝ) (cap : ℝ) (i : Fin n) : ℝ := min cap (max 0 (x i))

private theorem split_loss {a r cap : ℝ} (hr : 0 ≤ r) (hl : r ≤ cap) :
    max 0 (a - r) = max 0 (a - cap) + max 0 (min cap (max 0 a) - r) := by
  rcases le_total a 0 with ha | ha
  · rw [max_eq_left ha, min_eq_right (hr.trans hl),
      max_eq_left (sub_nonpos.mpr (ha.trans hr)),
      max_eq_left (sub_nonpos.mpr (ha.trans (hr.trans hl))),
      max_eq_left (sub_nonpos.mpr hr), zero_add]
  rw [max_eq_right ha]
  rcases le_total a cap with h | h
  · rw [min_eq_right h, max_eq_left (sub_nonpos.mpr h), zero_add]
  · rw [min_eq_left h, max_eq_right (sub_nonneg.mpr (hl.trans h)),
      max_eq_right (sub_nonneg.mpr h), max_eq_right (sub_nonneg.mpr hl)]
    ring

/-- Separate unavoidable shortage from the component affected by procurement. -/
theorem tail_split (d : FinDist (Fin n)) (x : Fin n → ℝ) {r cap : ℝ}
    (hr : 0 ≤ r) (hl : r ≤ cap) :
    tailExcess n d.pmf x r = tailExcess n d.pmf x cap +
      d.expect (fun i => max (-r - -clipped x cap i) 0) := by
  unfold tailExcess
  rw [FinDist.expect_eq_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_eq_mul, show -r - -clipped x cap i = clipped x cap i - r by ring,
    max_comm (clipped x cap i - r) 0, ← mul_add]
  exact congrArg (d.pmf i * ·) (split_loss hr hl)

variable (d : FinDist (Fin n)) (x : Fin n → ℝ) (e : FinDist (Fin m)) (y : Fin m → ℝ)

/-- Signed cost premium of switching from forecast (d,x) to (e,y). -/
def premium (cap : ℝ) : ℝ :=
  tailExcess m e.pmf y cap - tailExcess n d.pmf x cap +
    FinDist.shortfallSlack d (fun i => -clipped x cap i) e (fun j => -clipped y cap j)

/-- An upper bound at each common feasible purchase, before reoptimization. -/
theorem cost_gap_le (p : ℝ) {r cap : ℝ} (hr : 0 ≤ r) (hl : r ≤ cap) :
    cost e.pmf y p r - cost d.pmf x p r ≤ premium d x e y cap := by
  have h := (FinDist.shortfallSlack_le_iff d (fun i => -clipped x cap i)
    e (fun j => -clipped y cap j) _).mp le_rfl (-r)
  unfold cost premium
  rw [tail_split e y hr hl, tail_split d x hr hl]
  linarith only [h]

private theorem supporting_price (law : FinDist (Fin m)) (loss : Fin m → ℝ)
    {r cap : ℝ} (hr : 0 ≤ r) (hl : r ≤ cap) :
    ∃ p : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ Optimal law.pmf loss cap p r := by
  refine ⟨strictMass law.pmf loss r, ?_, ?_, ?_⟩
  · refine Finset.sum_nonneg fun i _ => ?_
    split
    · exact law.nonneg i
    · exact le_rfl
  · refine le_trans ?_ law.sum_one.le
    apply Finset.sum_le_sum
    intro i _
    split
    · exact le_rfl
    · exact law.nonneg i
  · apply (optimal_iff law.pmf loss law.nonneg hr hl).mpr
    refine ⟨Or.inr le_rfl, Or.inr ?_⟩
    unfold strictMass inclusiveMass
    apply Finset.sum_le_sum
    intro i _
    by_cases h : r < loss i
    · rw [ite_eq_left h, ite_eq_left h.le]
    · rw [ite_eq_right h]
      split
      · exact law.nonneg i
      · exact le_rfl

/-- At a worst price a clipped baseline loss is optimal for both forecasts.
This remains true for a binding or zero capacity limit. -/
theorem common_knot {cap : ℝ} (hc : 0 ≤ cap) :
    ∃ (i : Fin n) (p : ℝ), 0 ≤ p ∧ p ≤ 1 ∧
      Optimal d.pmf x cap p (clipped x cap i) ∧ Optimal e.pmf y cap p (clipped x cap i) ∧
      cost e.pmf y p (clipped x cap i) - cost d.pmf x p (clipped x cap i) =
        premium d x e y cap := by
  obtain ⟨i, hi⟩ := FinDist.shortfallSlack_attained d (fun a => -clipped x cap a)
    e (fun b => -clipped y cap b)
  have hr : 0 ≤ clipped x cap i := le_min hc (le_max_left _ _)
  have hl : clipped x cap i ≤ cap := min_le_left _ _
  obtain ⟨p, hp, hu, he⟩ := supporting_price e y hr hl
  have hg : cost e.pmf y p (clipped x cap i) - cost d.pmf x p (clipped x cap i) =
      premium d x e y cap := by
    unfold cost premium
    rw [tail_split e y hr hl, tail_split d x hr hl, hi]
    ring
  refine ⟨i, p, hp, hu, ⟨hr, hl, ?_⟩, he, hg⟩
  intro s hs hs'
  linarith only [he.2.2 s hs hs', hg, cost_gap_le d x e y p hs hs']

/-- The premium is the attained maximum difference of the two optimized
costs. All minimizers are covered, including ties at the capacity limit. -/
theorem sharp_premium {cap : ℝ} (hc : 0 ≤ cap) :
    IsGreatest {z : ℝ | ∃ p r s : ℝ, 0 ≤ p ∧ p ≤ 1 ∧
        Optimal d.pmf x cap p r ∧ Optimal e.pmf y cap p s ∧
        z = cost e.pmf y p s - cost d.pmf x p r}
      (premium d x e y cap) := by
  obtain ⟨i, p, hp, hu, hd, he, hg⟩ := common_knot d x e y hc
  refine ⟨⟨p, clipped x cap i, clipped x cap i, hp, hu, hd, he, hg.symm⟩, ?_⟩
  rintro z ⟨q, r, s, _, _, h₁, h₂, rfl⟩
  linarith only [h₂.2.2 r h₁.1 h₁.2.1, cost_gap_le d x e y q h₁.1 h₁.2.1]

/-- With limit one, switching from a certain five to a certain two saves
three at every price. A clipped-only comparison would miss the saving. -/
theorem binding_example (a : FinDist (Fin n)) (b : FinDist (Fin m)) :
    premium a (fun _ => 5) b (fun _ => 2) 1 = -3 := by
  unfold premium clipped tailExcess
  rw [FinDist.shortfallSlack_const]
  norm_num [← Finset.sum_mul, a.sum_one, b.sum_one]

end EnergyLib.Reliability.CapacityCertificate
