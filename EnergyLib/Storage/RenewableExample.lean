-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSaturation

/-!
# Generation versus storage, and a limit of the finite-menu theorem

Demand is one kWh per slot. The two plant profiles are (3,1,0) and (0,1,3).
A change of day can join the two dark slots, with a dim slot on either side.
One unit of plant and two kWh of storage uniquely minimize the sum of their
numerical sizes at equal normalized prices. All data here are synthetic.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

/-- Each type has one bright, one dim and one dark slot. -/
def twilightYield (a : Bool) (k : ℕ) : ℝ :=
  if k = 1 then 1 else if k = (if a then 0 else 2) then 3 else 0

/-- The entire design region, including its boundary. The three constraints come
from recurring balance, two dark slots, and the surrounding four-slot window. -/
theorem twilight_iff (x B : ℝ) (hx : 0 ≤ x) :
    AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x) ↔
      3 ≤ 4 * x ∧ 2 ≤ B ∧ 4 ≤ 2 * x + B := by
  have hd : ∀ _ : Bool, ∀ k, k < 3 → 0 ≤ steadyDemand k := by
    intros
    norm_num [steadyDemand]
  have hg : ∀ a k, k < 3 → 0 ≤ twilightYield a k := by
    intro a k _
    unfold twilightYield
    split_ifs <;> norm_num
  constructor
  · intro h
    have hw := (allOrders_plant_iff (by decide : 0 < 3) hd hg hx).mp h
    have hday := hw (.inl true)
    have hdark := hw (.inr (.inr (true, false, 2, 1)))
    have hdim := hw (.inr (.inr (true, false, 1, 2)))
    norm_num [windowEnergy, storeCredit, cumEnergy, steadyDemand, twilightYield,
      Finset.sum_range_succ] at hday hdark hdim
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hday, hdark, hdim⟩
    have hb (a : Bool) : 0 ≤ cumEnergy (surplus steadyDemand (plantOutput twilightYield x a)) 3 := by
      cases a <;> norm_num [cumEnergy, surplus, steadyDemand, plantOutput, twilightYield,
        Finset.sum_range_succ] <;> linarith
    have hw (a : Bool) : maxDrawdown (surplus steadyDemand (plantOutput twilightYield x a)) 3
        ≤ B / 2 := by
      cases a <;> norm_num [maxDrawdown, runningHigh, cumEnergy, surplus, steadyDemand,
        plantOutput, twilightYield, Finset.sum_range_succ, max_le_iff, sub_le_iff_le_add] <;>
        repeat' first | constructor | linarith
    have h := allOrders_double (day := 3) (reserve := 0) (demand := fun _ => steadyDemand)
      (refill := plantOutput twilightYield x) (by decide) hd
      (fun a k hk => mul_nonneg hx (hg a k hk)) hb hw
    rwa [show (0 : ℝ) + 2 * (B / 2) = B by ring] at h

/-- At equal normalized prices, a budget of three buys service in every order. -/
theorem twilight_budget_iff (K : ℝ) :
    (∃ x B : ℝ, 0 ≤ x ∧ 0 ≤ B ∧ x + B ≤ K ∧
      AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x)) ↔ 3 ≤ K := by
  constructor
  · rintro ⟨x, B, hx, _, hc, h⟩
    rw [twilight_iff x B hx] at h
    linarith only [hc, h.2.1, h.2.2]
  · intro h
    refine ⟨1, 2, by norm_num, by norm_num, by linarith, ?_⟩
    rw [twilight_iff 1 2 (by norm_num)]
    norm_num

/-- Every design that fits the minimum budget has the same two sizes. -/
theorem twilight_unique {x B : ℝ} (hx : 0 ≤ x) (hc : x + B ≤ 3)
    (h : AllOrders 3 0 B (fun _ => steadyDemand) (plantOutput twilightYield x)) :
    x = 1 ∧ B = 2 := by
  rw [twilight_iff x B hx] at h
  constructor <;> linarith only [h.2.1, h.2.2, hc]

/-! ### Why a finite menu matters

A continuously varying first slot can be positive in every profile while
approaching zero. With a guaranteed second-slot yield of two, storage of one
is necessary even for arbitrarily large finite plants, and is also sufficient.
-/

/-- Each first slot yields some strictly positive amount, with no uniform floor. -/
def faintYield (a : {z : ℝ // 0 < z}) (k : ℕ) : ℝ := if k = 0 then a.val else 2

theorem faintYield_pos (a : {z : ℝ // 0 < z}) (k : ℕ) : 0 < faintYield a k := by
  unfold faintYield
  split
  · exact a.property
  · norm_num

/-- Without finiteness, checking only exactly dark intervals can miss the floor.
No slot is dark, yet the required battery stays at one for all sizes at least one. -/
theorem faintYield_storage_iff (x B : ℝ) (hx : 1 ≤ x) :
    AllOrders 2 0 B (fun _ => steadyDemand) (plantOutput faintYield x) ↔ 1 ≤ B := by
  have hx' : 0 < x := by linarith
  have hd : ∀ _ : {z : ℝ // 0 < z}, ∀ k, k < 2 → 0 ≤ steadyDemand k := by
    intros
    norm_num [steadyDemand]
  have hg : ∀ a k, k < 2 → 0 ≤ faintYield a k := fun a k _ => (faintYield_pos a k).le
  constructor
  · intro h
    by_contra! hB
    let a : {z : ℝ // 0 < z} := ⟨(1 - B) / (2 * x), div_pos (by linarith) (by positivity)⟩
    have hw := (allOrders_plant_iff (by decide : 0 < 2) hd hg hx'.le).mp h
      (.inr (.inl (a, 0, 1)))
    norm_num [windowEnergy, storeCredit, cumEnergy, Finset.sum_range_succ, steadyDemand,
      faintYield] at hw
    have ha : a.val * (2 * x) = 1 - B := div_mul_cancel₀ _ (by positivity)
    linarith only [ha, hw, hB]
  · intro hB
    rw [allOrders_iff (refill := plantOutput faintYield x) (by decide : 0 < 2) hd
      (fun a k hk => mul_nonneg hx'.le (hg a k hk)), sub_zero]
    let f := fun a => surplus steadyDemand (plantOutput faintYield x a)
    have h0 (a) : 0 ≤ x * (a : {z : ℝ // 0 < z}).val :=
      mul_nonneg hx'.le a.property.le
    change DayTest 2 f B
    refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
    · norm_num [f, surplus, plantOutput, faintYield, steadyDemand, cumEnergy, Finset.sum_range_succ]
      linarith only [hx, h0 a]
    · rw [maxDrawdown_le_iff]
      intro i j hij hj
      interval_cases j <;> interval_cases i <;>
        norm_num [f, surplus, plantOutput, faintYield, steadyDemand, cumEnergy,
          Finset.sum_range_succ] <;> linarith only [hx, hB, h0 a]
    · obtain ⟨i, hi, ei⟩ := maxPrefix_attained 2 (f a)
      obtain ⟨j, hj, ej⟩ := minPrefix_attained 2 (f b)
      rw [← ei, ← ej]
      interval_cases i <;> interval_cases j <;>
        norm_num [f, surplus, plantOutput, faintYield, steadyDemand, cumEnergy,
          Finset.sum_range_succ] <;> linarith only [hx, hB, h0 a, h0 b]

end
end EnergyLib.Storage
