-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.SwitchingDays
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum

/-!
# Sizing a renewable source and a store together

A unit of plant offers `generation a k` kWh in slot `k` of day type `a`.
The available energy scales linearly with installed size. Curtailment is free.
There are no imports, no storage losses and no separate power limits.

Each inequality uses either a whole day's balance, an interval inside a day, or a
suffix and prefix on opposite sides of midnight. A battery helps with the last two
but cannot fund a recurring daily shortfall. The inverse sizing formula gives the
minimum plant for any fixed store, including the smallest store that any plant
can achieve.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

section Ratio

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- The largest lower bound, including the nonnegativity constraint. -/
def scaleFloor (a r : κ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i => if 0 < a i then max 0 (r i / a i) else 0)

/-- The floor collects only positive-coefficient rows. -/
theorem scaleFloor_le_iff (a r : κ → ℝ) (x : ℝ) :
    scaleFloor a r ≤ x ↔ 0 ≤ x ∧ ∀ i, 0 < a i → r i / a i ≤ x := by
  rw [scaleFloor, Finset.sup'_le_iff]
  constructor
  · intro h
    constructor
    · obtain ⟨i⟩ := ‹Nonempty κ›
      have hi := h i (Finset.mem_univ i)
      split_ifs at hi
      · exact (max_le_iff.mp hi).1
      · exact hi
    · intro i hi
      have b := h i (Finset.mem_univ i)
      rw [ite_eq_left hi] at b
      exact (max_le_iff.mp b).2
  · rintro ⟨hx, h⟩ i _
    split_ifs with hi
    · exact max_le hx (h i hi)
    · exact hx

end Ratio

variable {ι : Type*} {day : ℕ} {demand generation : ι → ℕ → ℝ}
  {reserve capacity x : ℝ}

/-- A recurring day, a within-day interval, or two pieces spanning a change of day.
A reversed interval is truncated to the empty interval. -/
abbrev SupplyWindow (ι : Type*) (day : ℕ) :=
  ι ⊕ (ι × Fin (day + 1) × Fin (day + 1)) ⊕ (ι × ι × Fin (day + 1) × Fin (day + 1))

/-- Energy in a test window, measured in the same units as the input profile. -/
def windowEnergy (f : ι → ℕ → ℝ) : SupplyWindow ι day → ℝ
  | .inl a => cumEnergy (f a) day
  | .inr (.inl (a, i, j)) =>
      cumEnergy (f a) j - cumEnergy (f a) (min i.val j.val)
  | .inr (.inr (a, b, i, j)) =>
      cumEnergy (f a) day - cumEnergy (f a) i + cumEnergy (f b) j

/-- A store can contribute once across an interval, and never to recurring balance. -/
def storeCredit : SupplyWindow ι day → ℝ
  | .inl _ => 0
  | .inr _ => 1

theorem windowEnergy_nonneg (h : ∀ a k, k < day → 0 ≤ generation a k)
    (w : SupplyWindow ι day) : 0 ≤ windowEnergy generation w := by
  have mono (a : ι) (i j : ℕ) (hij : i ≤ j) (hj : j ≤ day) :
      cumEnergy (generation a) i ≤ cumEnergy (generation a) j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      rw [prefix_succ]
      exact (ih (by omega)).trans (le_add_of_nonneg_right (h a j hj))
  have pos (a : ι) (i : ℕ) (hi : i ≤ day) : 0 ≤ cumEnergy (generation a) i := by
    simpa only [prefix_zero] using mono a 0 i (Nat.zero_le _) hi
  rcases w with a | (⟨a, i, j⟩ | ⟨a, b, i, j⟩)
  · exact pos a day le_rfl
  · exact sub_nonneg.mpr (mono a _ j (min_le_right _ _) (Nat.le_of_lt_succ j.isLt))
  · exact add_nonneg (sub_nonneg.mpr (mono a _ day (Nat.le_of_lt_succ i.isLt) le_rfl))
      (pos b j (Nat.le_of_lt_succ j.isLt))

theorem dayTest_iff_windows (net : ι → ℕ → ℝ) (B : ℝ) :
    DayTest day net B ↔ ∀ w : SupplyWindow ι day, -windowEnergy net w ≤ storeCredit w * B := by
  constructor
  · rintro ⟨hbal, hrun, hcross⟩ (a | (⟨a, i, j⟩ | ⟨a, b, i, j⟩))
    · simpa [windowEnergy, storeCredit] using hbal a
    · have h := (maxDrawdown_le_iff _ _ _).mp (hrun a) _ j.val
        (min_le_right i.val j.val) (Nat.le_of_lt_succ j.isLt)
      simp only [windowEnergy, storeCredit, one_mul, neg_sub]
      exact h
    · have hi := (prefix_mem_interval (net a) (Nat.le_of_lt_succ i.isLt)).2
      have hj := (prefix_mem_interval (net b) (Nat.le_of_lt_succ j.isLt)).1
      simp only [windowEnergy, storeCredit, one_mul]
      linarith only [hi, hj, hcross a b]
  · intro h
    refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
    · simpa [windowEnergy, storeCredit] using h (.inl a)
    · rw [maxDrawdown_le_iff]
      intro i j hij hj
      simpa [windowEnergy, storeCredit, min_eq_left hij] using
        h (.inr (.inl (a, ⟨i, by omega⟩, ⟨j, by omega⟩)))
    · obtain ⟨i, hi, ei⟩ := maxPrefix_attained day (net a)
      obtain ⟨j, hj, ej⟩ := minPrefix_attained day (net b)
      have hw := h (.inr (.inr (a, b, ⟨i, by omega⟩, ⟨j, by omega⟩)))
      simp only [windowEnergy, storeCredit, one_mul] at hw
      linarith only [hw, ei, ej]

/-- Installed size times the per-unit energy profile. -/
def plantOutput (generation : ι → ℕ → ℝ) (x : ℝ) (a : ι) (k : ℕ) : ℝ :=
  x * generation a k

theorem windowEnergy_surplus (d g : ι → ℕ → ℝ) (x : ℝ) (w : SupplyWindow ι day) :
    windowEnergy (fun a => surplus (d a) (plantOutput g x a)) w =
      x * windowEnergy g w - windowEnergy d w := by
  have hp (a : ι) (i : ℕ) : cumEnergy (surplus (d a) (plantOutput g x a)) i =
      x * cumEnergy (g a) i - cumEnergy (d a) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [prefix_succ, ih, prefix_succ, prefix_succ]
      unfold surplus plantOutput
      ring
  rcases w with a | (⟨a, i, j⟩ | ⟨a, b, i, j⟩) <;>
    simp only [windowEnergy, hp] <;> ring

/-- No finite-menu assumption is needed for the linear inequalities themselves.
The sufficiency direction inherits the full-start feedback plan of `DayTest.fullest`. -/
theorem allOrders_plant_iff (hday : 0 < day)
    (hd : ∀ a k, k < day → 0 ≤ demand a k)
    (hg : ∀ a k, k < day → 0 ≤ generation a k) (hx : 0 ≤ x) :
    AllOrders day reserve capacity demand (plantOutput generation x) ↔
      ∀ w : SupplyWindow ι day,
        windowEnergy demand w - storeCredit w * (capacity - reserve) ≤
          x * windowEnergy generation w := by
  rw [allOrders_iff (refill := plantOutput generation x) hday hd
    (fun a k hk => mul_nonneg hx (hg a k hk)), dayTest_iff_windows]
  apply forall_congr'
  intro w
  rw [windowEnergy_surplus]
  constructor <;> intro h <;> linarith only [h]

section Finite

variable [Fintype ι] [Nonempty ι]

/-- Required scale, excluding windows with zero yield. These must pass the separate
storage test in `allOrders_minimumPlant_iff`. -/
def minimumPlant (day : ℕ) (d g : ι → ℕ → ℝ) (B : ℝ) : ℝ :=
  scaleFloor (fun w : SupplyWindow ι day => windowEnergy g w)
    (fun w => windowEnergy d w - storeCredit w * B)

/-- Exact inverse sizing. The feasible sizes are either empty or a closed ray.
A positive deficit with zero yield defeats every finite installation. -/
theorem allOrders_minimumPlant_iff (hday : 0 < day)
    (hd : ∀ a k, k < day → 0 ≤ demand a k)
    (hg : ∀ a k, k < day → 0 ≤ generation a k) :
    (0 ≤ x ∧ AllOrders day reserve capacity demand (plantOutput generation x)) ↔
      (∀ w : SupplyWindow ι day, windowEnergy generation w = 0 →
        windowEnergy demand w ≤ storeCredit w * (capacity - reserve)) ∧
      minimumPlant day demand generation (capacity - reserve) ≤ x := by
  unfold minimumPlant
  rw [scaleFloor_le_iff]
  constructor
  · rintro ⟨hx, h⟩
    have hw := (allOrders_plant_iff hday hd hg hx).mp h
    refine ⟨fun w hz => ?_, hx, fun w hp => (div_le_iff₀ hp).mpr (hw w)⟩
    simpa only [hz, mul_zero, sub_nonpos] using hw w
  · rintro ⟨hz, hx, h⟩
    refine ⟨hx, (allOrders_plant_iff hday hd hg hx).mpr fun w => ?_⟩
    rcases (windowEnergy_nonneg hg w).eq_or_lt with he | hp
    · rw [← he, mul_zero, sub_nonpos]
      exact hz w he.symm
    · exact (div_le_iff₀ hp).mp (h w hp)

end Finite
end
end EnergyLib.Storage
