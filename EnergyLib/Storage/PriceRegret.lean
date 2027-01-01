-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableExample

/-!
# Sizing before the plant price is known

Normalize storage cost to one per usable kWh. Compare the committed design
with every feasible design at the realized price, allowing the benchmark to
change with price. Only the price varies. The twilight application inherits
free curtailment, lossless storage and arbitrary day switching.
-/

@[expose] public section

namespace EnergyLib.Storage

/-- A uniform bound on excess cost relative to every feasible competitor. -/
def RegretAt (F : ℝ → ℝ → Prop) (x B R p : ℝ) : Prop :=
  ∀ y C, F y C → p * x + B ≤ p * y + C + R

/-- Two prices suffice even if the feasible set is discrete or nonconvex. -/
theorem regret_endpoints_iff (F : ℝ → ℝ → Prop) (x B R l u : ℝ) (h : l ≤ u) :
    (∀ p, l ≤ p → p ≤ u → RegretAt F x B R p) ↔
      RegretAt F x B R l ∧ RegretAt F x B R u := by
  constructor
  · exact fun H => ⟨H l le_rfl h, H u h le_rfl⟩
  · rintro ⟨hl, hu⟩ p hp hq y C hf
    rcases le_total x y with e | e
    · linarith only [hl y C hf, mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr e)]
    · linarith only [hu y C hf, mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr e)]

/-- A committed plant and store serving every order of the two twilight profiles. -/
def TwilightDesign (x B : ℝ) : Prop :=
  0 ≤ x ∧ AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x)

/-- At prices straddling two, the two benchmark plants have sizes 1 and 3/4. -/
theorem twilight_regret_iff {a b : ℝ} (ha : 0 ≤ a) (hl : a ≤ 2) (hb : 0 ≤ b)
    (x B R : ℝ) :
    (∀ p, 2 - a ≤ p → p ≤ 2 + b → RegretAt TwilightDesign x B R p) ↔
      (2 - a) * x + B ≤ 4 - a + R ∧ (2 + b) * x + B ≤ 4 + 3 * b / 4 + R := by
  rw [regret_endpoints_iff _ _ _ _ _ _ (by linarith)]
  constructor
  · rintro ⟨h, k⟩
    have f : TwilightDesign 1 2 :=
      ⟨by norm_num, (twilight_iff 1 2 (by norm_num)).mpr (by norm_num)⟩
    have g : TwilightDesign (3 / 4) (5 / 2) :=
      ⟨by norm_num, (twilight_iff _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4)).mpr (by norm_num)⟩
    exact ⟨by linarith only [h _ _ f], by linarith only [k _ _ g]⟩
  · rintro ⟨h, k⟩
    constructor
    · rintro y C ⟨hy, hf⟩
      obtain ⟨_, hc, hw⟩ := (twilight_iff y C hy).mp hf
      rcases le_total y 1 with e | e
      · linarith only [h, hw, mul_nonneg ha (sub_nonneg.mpr e)]
      · linarith only [h, hc, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr e)]
    · rintro y C ⟨hy, hf⟩
      obtain ⟨hd, _, hw⟩ := (twilight_iff y C hy).mp hf
      linarith only [k, hw, mul_nonneg hb (sub_nonneg.mpr hd)]

/-- The exact minimax budget. The displacement from one unit of plant is
b / (4 (a + b)), balancing the two endpoint losses. -/
theorem twilight_minimax_iff {a b : ℝ} (ha : 0 < a) (hl : a ≤ 2) (hb : 0 < b)
    (R : ℝ) :
    (∃ x B, TwilightDesign x B ∧
      ∀ p, 2 - a ≤ p → p ≤ 2 + b → RegretAt TwilightDesign x B R p) ↔
      a * (b / (4 * (a + b))) ≤ R := by
  let t := b / (4 * (a + b))
  have ht : 0 ≤ t := by unfold t; positivity
  have he : t * (4 * (a + b)) = b := div_mul_cancel₀ _ (by positivity)
  have hq : t ≤ 1 / 4 := by
    unfold t
    apply (div_le_iff₀ (by positivity : 0 < 4 * (a + b))).mpr
    linarith
  change _ ↔ a * t ≤ R
  constructor
  · rintro ⟨x, B, ⟨hx, hf⟩, hr⟩
    obtain ⟨_, _, hw⟩ := (twilight_iff x B hx).mp hf
    obtain ⟨h, k⟩ := (twilight_regret_iff ha.le hl hb.le x B R).mp hr
    rcases le_total x (1 - t) with e | e
    · linarith only [h, hw, mul_le_mul_of_nonneg_left e ha.le]
    · linarith only [k, hw, he, mul_le_mul_of_nonneg_left e hb.le]
  · intro h
    have hx : 0 ≤ 1 - t := by linarith
    refine ⟨1 - t, 2 + 2 * t, ⟨hx, (twilight_iff _ _ hx).mpr ?_⟩,
      (twilight_regret_iff ha.le hl hb.le _ _ _).mpr ?_⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith only [h], by linarith only [h, he]⟩

end EnergyLib.Storage
