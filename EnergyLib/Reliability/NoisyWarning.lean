-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.WarningCapital

/-!
# Imperfect reports and investment

Two equally likely outages of D usable kWh. A symmetric report is wrong
with probability e. Before the report buy x,y local kWh and H transferable
kWh. After each report route u or v to West and the rest to East. Residual
demand is purchased at emergency price V. All rates use one planning period.
-/
@[expose] public noncomputable section
namespace EnergyLib.NoisyWarning
open EnergyLib.WarningCapital

variable (D H p V e : ℝ)

def Allowed (x y u v : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ u ∧ u ≤ H ∧ 0 ≤ v ∧ v ≤ H

def rightGap (x y u v : ℝ) :=
  max 0 (D-x-u) + max 0 (D-y-(H-v))

def wrongGap (x y u v : ℝ) :=
  max 0 (D-x-v) + max 0 (D-y-(H-u))

def cost (x y u v : ℝ) :=
  p*(x+y) + (1-e)*V/2 * rightGap D H x y u v + e*V/2 * wrongGap D H x y u v

def frontier := 2*p*(D-H) + H * min p (e*V)

/-- Full support means both outcomes must be covered after each report. -/
theorem robust (x y : ℝ) :
    (∃ u v, Allowed H x y u v ∧ D ≤ x+u ∧ D ≤ y+(H-u) ∧
      D ≤ x+v ∧ D ≤ y+(H-v)) ↔ Blind D D H x y := by
  constructor
  · rintro ⟨u, v, ⟨hx, hy, hu, hu', _⟩, h, k, _⟩
    exact ⟨hx, hy, u, H-u, hu, sub_nonneg.mpr hu', by linarith, h, k⟩
  · rintro ⟨hx, hy, u, v, hu, hv, hb, h, k⟩
    have l : u ≤ H := by linarith
    exact ⟨u, u, ⟨hx, hy, hu, l, hu, l⟩, h, by linarith, h, by linarith⟩

theorem weights (hp : 0 ≤ p) (hv : 2*p ≤ V) (he : 0 ≤ e) (hf : e ≤ 1/2) :
    0 ≤ min p (e*V) ∧ p - min p (e*V)/2 ≤ (1-e)*V/2 := by
  have hV : 0 ≤ V := by linarith
  refine ⟨le_min hp (mul_nonneg he hV), ?_⟩
  have low := mul_le_mul_of_nonneg_right hf hV
  rw [min_def]
  split <;> linarith

theorem lower (hp : 0 ≤ p) (hv : 2*p ≤ V) (he : 0 ≤ e) (hf : e ≤ 1/2)
    {x y u v : ℝ} (h : Allowed H x y u v) :
    frontier D H p V e ≤ cost D H p V e x y u v := by
  obtain ⟨_, _, _, hu, hv', _⟩ := h
  let R := rightGap D H x y u v
  let S := wrongGap D H x y u v
  have hr : 0 ≤ R := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have hs : 0 ≤ S := add_nonneg (le_max_left _ _) (le_max_left _ _)
  have a : D-x-u + (D-y-(H-v)) ≤ R := add_le_add (le_max_right _ _) (le_max_right _ _)
  have b : D-x-v + (D-y-(H-u)) ≤ S := add_le_add (le_max_right _ _) (le_max_right _ _)
  let m := min p (e*V)
  obtain ⟨hm, hw⟩ := weights p V e hp hv he hf
  have h1 := mul_le_mul_of_nonneg_right hw hr
  have h2 := mul_le_mul_of_nonneg_right (min_le_right p (e*V)) hs
  have h3 := mul_le_mul_of_nonneg_left (show 2*D-2*H-x-y ≤ R by linarith)
    (sub_nonneg.mpr (min_le_left p (e*V)))
  have h4 := mul_le_mul_of_nonneg_left (show 4*D-2*H-2*x-2*y ≤ R+S by linarith) hm
  change 2*p*(D-H) + H*m ≤ p*(x+y) + (1-e)*V/2*R + e*V/2*S
  unfold m
  linarith only [h1, h2, h3, h4]

theorem minimum (hh : 0 ≤ H) (hd : H ≤ D) (hp : 0 ≤ p) (hv : 2*p ≤ V)
    (he : 0 ≤ e) (hf : e ≤ 1/2) :
    IsLeast {c | ∃ x y u v, Allowed H x y u v ∧ c = cost D H p V e x y u v}
      (frontier D H p V e) := by
  constructor
  · rcases le_total p (e*V) with h | h
    · refine ⟨D-H, D, H, H, ⟨by linarith, by linarith, hh, le_rfl, hh, le_rfl⟩, ?_⟩
      unfold frontier cost rightGap wrongGap
      rw [min_eq_left h]
      rw [show D-(D-H)-H = 0 by ring, show D-D-(H-H) = 0 by ring, max_self]
      ring
    · refine ⟨D-H, D-H, H, 0, ⟨by linarith, by linarith, hh, le_rfl, le_rfl, hh⟩, ?_⟩
      unfold frontier cost rightGap wrongGap
      rw [min_eq_right h]
      rw [show D-(D-H)-H = 0 by ring, show D-(D-H)-(H-0) = 0 by ring,
        show D-(D-H)-0 = H by ring, show D-(D-H)-(H-H) = H by ring,
        max_self, max_eq_right hh]
      ring
  · rintro _ ⟨x, y, u, v, h, rfl⟩
    exact lower D H p V e hp hv he hf h

theorem fee (f : ℝ) :
    frontier D H p V e + f ≤ p*(2*D-H) ↔ f ≤ H*max 0 (p-e*V) := by
  unfold frontier
  rcases le_total p (e*V) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonpos.mpr h)]
    constructor <;> intro h' <;> linarith
  · rw [min_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    constructor <;> intro h' <;> linarith

/-- A communication offer has a rate, a delivered error and a fixed charge.
Bandwidth is priced per unit of rate. -/
structure Offer where
  rate : ℝ
  error : ℝ
  charge : ℝ

variable (K c tariff : ℝ)

def line (o : Offer) := if c + min p (o.error*V) ≤ 2*p then K else 0

def quote (o : Offer) (h : ℝ) :=
  frontier D h p V o.error + c*h + o.charge + tariff*o.rate

theorem line_best (hk : 0 ≤ K) (o : Offer) :
    IsLeast {v | ∃ h ∈ Set.Icc 0 K, v = quote D p V c tariff o h}
      (quote D p V c tariff o (line p V K c o)) := by
  constructor
  · refine ⟨line p V K c o, ?_, rfl⟩
    unfold line
    split <;> exact ⟨by linarith, by linarith⟩
  · rintro _ ⟨h, ⟨hl, hu⟩, rfl⟩
    unfold quote frontier line
    split
    · rename_i hcost
      linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hcost)]
    · rename_i hcost
      linarith [mul_nonneg hl (sub_nonneg.mpr (le_of_not_ge hcost))]

/-- Joint attainment over a finite nonempty catalogue, line sizing,
dedicated batteries and both report-dependent routing decisions. -/
theorem joint {ι : Type} [Fintype ι] [Nonempty ι] (o : ι → Offer)
    (hk : 0 ≤ K) (hd : K ≤ D) (hp : 0 ≤ p) (hv : 2*p ≤ V)
    (he : ∀ i, 0 ≤ (o i).error) (hf : ∀ i, (o i).error ≤ 1/2) :
    ∃ i h x y u v, h ∈ Set.Icc 0 K ∧ Allowed h x y u v ∧
      cost D h p V (o i).error x y u v + c*h + (o i).charge + tariff*(o i).rate =
        quote D p V c tariff (o i) h ∧
      ∀ j k X Y U Z, k ∈ Set.Icc 0 K → Allowed k X Y U Z →
        quote D p V c tariff (o i) h ≤
          cost D k p V (o j).error X Y U Z + c*k + (o j).charge + tariff*(o j).rate := by
  let f := fun i => quote D p V c tariff (o i) (line p V K c (o i))
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  obtain ⟨h, hh, eq⟩ := (line_best D p V K c tariff hk (o i)).1
  obtain ⟨x, y, u, v, ok, val⟩ :=
    (minimum D h p V (o i).error hh.1 (hh.2.trans hd) hp hv (he i) (hf i)).1
  refine ⟨i, h, x, y, u, v, hh, ok, ?_, ?_⟩
  · unfold quote
    rw [val]
  · intro j k X Y U Z hK ha
    rw [← eq]
    apply (hi j (Finset.mem_univ j)).trans
    apply ((line_best D p V K c tariff hk (o j)).2
      (show quote D p V c tariff (o j) k ∈ _ from ⟨k, hK, rfl⟩)).trans
    unfold quote
    linarith [lower D k p V (o j).error hp hv (he j) (hf j) ha]

/-- Delivered error for independent forecast and decoder flips. -/
def delivered (s b : ℝ) := s*(1-b)+(1-s)*b

/-- Exactly two or all three independent bit flips. -/
def majority (b : ℝ) := 3*b^2*(1-b)+b^3

theorem repetition_gain (s b : ℝ) :
    delivered s b - delivered s (majority b) = (1-2*s)*b*(1-b)*(1-2*b) := by
  unfold delivered majority
  ring

/-- The extra two transmissions have this exact break-even rate at a
fixed physical build. The minimum clips savings when both offers are bad. -/
theorem repeat_iff (s b t : ℝ) :
    frontier D H p V (delivered s (majority b)) + 3*t ≤
      frontier D H p V (delivered s b) + t ↔
    t ≤ H * (min p (delivered s b * V) - min p (delivered s (majority b) * V))/2 := by
  unfold frontier
  constructor <;> intro h <;> linarith

theorem bad_forecast :
    frontier 8 8 100 500 (1/4) = 800 ∧
    frontier 8 8 100 500 (1/10) = 400 := by
  norm_num [frontier, min_def]

end EnergyLib.NoisyWarning
