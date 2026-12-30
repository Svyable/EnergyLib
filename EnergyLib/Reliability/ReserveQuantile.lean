-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Reliability

/-!
# E070. Optimal procurement against weighted shortages

Procure a common reserve r in [0, cap] before learning the scenario. Each
unit offsets one unit of shortage. In a one-hour model use kWh, a price
per kWh of reserve, and weights equal to scenario probability times the
penalty per unserved kWh. A zero weight is allowed. The algebra also works
for signed net demands and prices. There is no network or duration model.

The decision is continuous. It suffices to compare endpoints and observed
shortages within the interval. The two one-sided tail tests describe *all*
minimizers, including ties, flat segments and a binding procurement cap.
-/

@[expose] public section

namespace EnergyLib.Reliability.ReserveQuantile

open EnergyLib.Foundations.Reliability

noncomputable section

variable {n : ℕ} (w loss : Fin n → ℝ)

/-- Total reserve payment plus the residual weighted shortfall. -/
def cost (price r : ℝ) : ℝ := price * r + tailExcess n w loss r

/-- Saving rate immediately to the right of the current reserve. -/
def strictMass (r : ℝ) : ℝ := ∑ i, if r < loss i then w i else 0

/-- Saving rate immediately to the left, including cases tied at r. -/
def inclusiveMass (r : ℝ) : ℝ := ∑ i, if r ≤ loss i then w i else 0

/-- Distinct feasible breakpoints, including both procurement limits. -/
def knots (cap : ℝ) : Finset ℝ :=
  insert 0 (insert cap ((Finset.univ.image loss).filter fun x => 0 ≤ x ∧ x ≤ cap))

/-- Optimality against every real procurement in the interval. -/
def Optimal (cap price r : ℝ) : Prop :=
  0 ≤ r ∧ r ≤ cap ∧ ∀ s : ℝ, 0 ≤ s → s ≤ cap → cost w loss price r ≤ cost w loss price s

theorem mem_knots (cap x : ℝ) :
    x ∈ knots loss cap ↔ x = 0 ∨ x = cap ∨ (∃ i, loss i = x) ∧ 0 ≤ x ∧ x ≤ cap := by
  simp [knots]

theorem knot_bounds {cap x : ℝ} (hc : 0 ≤ cap) (hx : x ∈ knots loss cap) :
    0 ≤ x ∧ x ≤ cap := by
  rcases (mem_knots loss cap x).mp hx with h | h | h
  · subst x
    exact ⟨le_rfl, hc⟩
  · subst x
    exact ⟨hc, le_rfl⟩
  · exact h.2

/-- Sandwich every secant by the endpoint saving rates. -/
theorem tail_drop_bounds (hw : ∀ i, 0 ≤ w i) {a b : ℝ} (hab : a ≤ b) :
    inclusiveMass w loss b * (b - a) ≤ tailExcess n w loss a - tailExcess n w loss b ∧
    tailExcess n w loss a - tailExcess n w loss b ≤ strictMass w loss a * (b - a) := by
  unfold inclusiveMass strictMass tailExcess
  rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
  constructor
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : b ≤ loss i
    · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr (hab.trans h)),
        max_eq_right (sub_nonneg.mpr h)]
      exact le_of_eq (by ring)
    · rw [ite_eq_right h, zero_mul, max_eq_left (sub_nonpos.mpr ((not_le.mp h).le)),
        mul_zero, sub_zero]
      exact mul_nonneg (hw i) (le_max_left _ _)
  · refine Finset.sum_le_sum fun i _ => ?_
    by_cases h : a < loss i
    · rw [ite_eq_left h, max_eq_right (sub_nonneg.mpr h.le)]
      have hle := mul_le_mul_of_nonneg_left (le_max_right (0 : ℝ) (loss i - b)) (hw i)
      linarith
    · have hle := not_lt.mp h
      rw [ite_eq_right h, max_eq_left (sub_nonpos.mpr hle),
        max_eq_left (sub_nonpos.mpr (hle.trans hab)), mul_zero, sub_self, zero_mul]

/-- E070. With normalized nonnegative weights the stop-loss curve falls
by at most the increase in reserve. The bound is tight below all losses. -/
theorem normalized_drop (hw : ∀ i, 0 ≤ w i) (ht : (∑ i, w i) = 1)
    {a b : ℝ} (hab : a ≤ b) :
    0 ≤ tailExcess n w loss a - tailExcess n w loss b ∧
    tailExcess n w loss a - tailExcess n w loss b ≤ b - a := by
  have hi : 0 ≤ inclusiveMass w loss b := by
    refine Finset.sum_nonneg fun i _ => ?_
    split <;> simp [hw i]
  have hs : strictMass w loss a ≤ 1 := by
    rw [← ht]
    refine Finset.sum_le_sum fun i _ => ?_
    split <;> simp [hw i]
  obtain ⟨hl, hu⟩ := tail_drop_bounds w loss hw hab
  refine ⟨(mul_nonneg hi (sub_nonneg.mpr hab)).trans hl, hu.trans ?_⟩
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hab)

/-- Between consecutive breakpoints the secant bounds agree exactly. -/
theorem gap_mass {a b : ℝ} (hab : a < b)
    (hgap : ∀ i, a < loss i → b ≤ loss i) :
    strictMass w loss a = inclusiveMass w loss b := by
  unfold strictMass inclusiveMass
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : a < loss i
  · rw [ite_eq_left h, ite_eq_left (hgap i h)]
  · rw [ite_eq_right h, ite_eq_right (fun hb : b ≤ loss i => h (hab.trans_le hb))]

/-- A finite comparison implies the two tail tests. Neither test asks for
a perturbation through a binding endpoint. -/
theorem tests_of_knots (hw : ∀ i, 0 ≤ w i) {cap price r : ℝ}
    (hr : 0 ≤ r) (hc : r ≤ cap)
    (hbest : ∀ s ∈ knots loss cap, cost w loss price r ≤ cost w loss price s) :
    (r = cap ∨ strictMass w loss r ≤ price) ∧
    (r = 0 ∨ price ≤ inclusiveMass w loss r) := by
  constructor
  · rcases hc.eq_or_lt with h | h
    · exact Or.inl h
    right
    let upper := (knots loss cap).filter fun x => r < x
    have hne : upper.Nonempty :=
      ⟨cap, Finset.mem_filter.mpr ⟨(mem_knots loss cap cap).mpr (Or.inr (Or.inl rfl)), h⟩⟩
    obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image upper (fun x => x) hne
    obtain ⟨hsK, hrs⟩ := Finset.mem_filter.mp hs
    have hsc := (knot_bounds loss (hr.trans hc) hsK).2
    have heq : strictMass w loss r = inclusiveMass w loss s := by
      apply gap_mass w loss hrs
      intro i hi
      by_cases hi' : loss i ≤ cap
      · apply hmin (loss i)
        exact Finset.mem_filter.mpr ⟨(mem_knots loss cap _).mpr
          (Or.inr (Or.inr ⟨⟨i, rfl⟩, hr.trans hi.le, hi'⟩)), hi⟩
      · exact hsc.trans ((not_le.mp hi').le)
    have hb := hbest s hsK
    unfold cost at hb
    have hd := (tail_drop_bounds w loss hw hrs.le).1
    rw [← heq] at hd
    by_contra! hp
    linarith [mul_lt_mul_of_pos_right hp (sub_pos.mpr hrs)]
  · rcases hr.eq_or_lt with h | h
    · exact Or.inl h.symm
    right
    let lower := (knots loss cap).filter fun x => x < r
    have hne : lower.Nonempty :=
      ⟨0, Finset.mem_filter.mpr ⟨(mem_knots loss cap 0).mpr (Or.inl rfl), h⟩⟩
    obtain ⟨s, hs, hmax⟩ := Finset.exists_max_image lower (fun x => x) hne
    obtain ⟨hsK, hsr⟩ := Finset.mem_filter.mp hs
    have h0s := (knot_bounds loss (hr.trans hc) hsK).1
    have heq : strictMass w loss s = inclusiveMass w loss r := by
      apply gap_mass w loss hsr
      intro i hi
      by_contra! hi'
      have hmem : loss i ∈ lower := Finset.mem_filter.mpr ⟨(mem_knots loss cap _).mpr
        (Or.inr (Or.inr ⟨⟨i, rfl⟩, h0s.trans hi.le, hi'.le.trans hc⟩)), hi'⟩
      exact (not_le.mpr hi) (hmax (loss i) hmem)
    have hb := hbest s hsK
    unfold cost at hb
    have hd := (tail_drop_bounds w loss hw hsr.le).2
    rw [heq] at hd
    by_contra! hp
    linarith [mul_lt_mul_of_pos_right hp (sub_pos.mpr hsr)]

/-- At an interior optimum, inclusive and strict tail weights bracket price.
At a binding limit, only the feasible direction matters. -/
theorem optimal_iff (hw : ∀ i, 0 ≤ w i) {cap price r : ℝ} (hr : 0 ≤ r) (hc : r ≤ cap) :
    Optimal w loss cap price r ↔
      (r = cap ∨ strictMass w loss r ≤ price) ∧
      (r = 0 ∨ price ≤ inclusiveMass w loss r) := by
  constructor
  · intro h
    apply tests_of_knots w loss hw hr hc
    intro s hs
    obtain ⟨hs0, hsc⟩ := knot_bounds loss (hr.trans hc) hs
    exact h.2.2 s hs0 hsc
  · rintro ⟨hu, hl⟩
    refine ⟨hr, hc, ?_⟩
    intro s hs0 hsc
    unfold cost
    rcases lt_trichotomy r s with h | h | h
    · have hp := hu.resolve_left (ne_of_lt (h.trans_le hsc))
      linarith [(tail_drop_bounds w loss hw h.le).2,
        mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h.le)]
    · rw [h]
    · have hp := hl.resolve_left (ne_of_gt (hs0.trans_lt h))
      linarith [(tail_drop_bounds w loss hw h.le).1,
        mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr h.le)]

/-- Full continuous optimization reduces to at most n + 2 candidates. -/
theorem optimal_iff_knots (hw : ∀ i, 0 ≤ w i) {cap price r : ℝ} (hr : 0 ≤ r) (hc : r ≤ cap) :
    Optimal w loss cap price r ↔
      ∀ s ∈ knots loss cap, cost w loss price r ≤ cost w loss price s := by
  constructor
  · intro h s hs
    obtain ⟨hs0, hsc⟩ := knot_bounds loss (hr.trans hc) hs
    exact h.2.2 s hs0 hsc
  · intro h
    exact (optimal_iff w loss hw hr hc).mpr (tests_of_knots w loss hw hr hc h)

/-- One minimizer is always an endpoint or an actual scenario loss. -/
theorem exists_optimal_knot (hw : ∀ i, 0 ≤ w i) {cap : ℝ} (hc : 0 ≤ cap) (price : ℝ) :
    ∃ r ∈ knots loss cap, Optimal w loss cap price r := by
  have hne : (knots loss cap).Nonempty := ⟨0, (mem_knots loss cap 0).mpr (Or.inl rfl)⟩
  obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (knots loss cap) (cost w loss price) hne
  obtain ⟨hr0, hrc⟩ := knot_bounds loss hc hr
  exact ⟨r, hr, (optimal_iff_knots w loss hw hr0 hrc).mpr hmin⟩

/-- Strictly higher prices order *every* pair of optimal purchases. -/
theorem higher_price_le {cap p q r s : ℝ} (hpq : p < q)
    (hr : Optimal w loss cap p r) (hs : Optimal w loss cap q s) : s ≤ r := by
  have h₁ := hr.2.2 s hs.1 hs.2.1
  have h₂ := hs.2.2 r hr.1 hr.2.1
  unfold cost at h₁ h₂
  by_contra! h
  linarith [mul_pos (sub_pos.mpr hpq) (sub_pos.mpr h)]

/-- Two equal losses of 2 and one of 8. At price 2 the saving rate
falls from 3 to 1 at the tied loss. Exact minimum cost is 10. -/
theorem tied_example :
    let w : Fin 3 → ℝ := fun _ => 1
    let loss : Fin 3 → ℝ := fun i => if i = 0 then 8 else 2
    Optimal w loss 8 2 2 ∧ cost w loss 2 2 = 10 := by
  intro v d
  constructor
  · apply (optimal_iff v d (fun _ => zero_le_one) (cap := 8) (price := 2) (r := 2)
      (by norm_num) (by norm_num)).mpr
    simp only [strictMass, inclusiveMass, Fin.sum_univ_succ]
    norm_num [v, d]
  · norm_num [cost, tailExcess, Fin.sum_univ_succ, max_def, v, d]

end

end EnergyLib.Reliability.ReserveQuantile
