-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSizing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Splitting a fixed capital budget between complementary generators

Yields are kWh per unit of capital per slot. The store is already paid for.
The two directional floors measure compulsory spending on each source.
Tied windows impose a separate veto even when both floors vanish.
The model inherits free curtailment, lossless storage and arbitrary day order.

Design inspiration only: OpenAI, The arithmetic tensor curve (2026), XXIV,
reducing a global requirement to restricted tests. No arithmetic results assumed.
-/

@[expose] public section
namespace EnergyLib.Storage
noncomputable section

variable {κ : Type*} [Fintype κ] [Nonempty κ]

/-- Spend required on the first technology by rows where it wins. -/
def compulsorySpend (u v need : κ → ℝ) (K : ℝ) : ℝ :=
  scaleFloor (fun i => u i - v i) (fun i => need i - K * v i)

theorem compulsorySpend_le_iff (u v need : κ → ℝ) (K x : ℝ) :
    compulsorySpend u v need K ≤ x ↔
      0 ≤ x ∧ ∀ i, v i < u i → need i ≤ x * u i + (K - x) * v i := by
  rw [compulsorySpend, scaleFloor_le_iff]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [sub_pos]
  refine imp_congr_right fun h => ?_
  rw [div_le_iff₀ (sub_pos.mpr h)]
  constructor <;> intro b <;> linarith only [b]

/-- All feasible spending pairs lie on a closed segment, possibly empty. -/
theorem split_rows_iff (u v need : κ → ℝ) {K x y : ℝ} (hs : x + y = K) :
    (0 ≤ x ∧ 0 ≤ y ∧ ∀ i, need i ≤ x * u i + y * v i) ↔
      compulsorySpend u v need K ≤ x ∧ compulsorySpend v u need K ≤ y ∧
      ∀ i, u i = v i → need i ≤ K * v i := by
  rw [compulsorySpend_le_iff, compulsorySpend_le_iff,
    show K - x = y by linarith, show K - y = x by linarith]
  constructor
  · rintro ⟨hx, hy, h⟩
    refine ⟨⟨hx, fun i _ => h i⟩, ⟨hy, fun i _ => ?_⟩, fun i hi => ?_⟩
    · rw [add_comm]
      exact h i
    · simpa only [← hs, add_mul, hi] using h i
  · rintro ⟨⟨hx, hu⟩, ⟨hy, hv⟩, ht⟩
    refine ⟨hx, hy, fun i => ?_⟩
    rcases lt_trichotomy (u i) (v i) with h | h | h
    · rw [add_comm]
      exact hv i h
    · rw [h, ← add_mul, hs]
      exact ht i h
    · exact hu i h

variable {ι : Type*} {day : ℕ} {d g f : ι → ℕ → ℝ}

/-- Joint production from independent capital allocations. -/
def mixedYield (g f : ι → ℕ → ℝ) (x y : ℝ) (a : ι) (k : ℕ) : ℝ :=
  x * g a k + y * f a k

theorem windowEnergy_mixedYield (g f : ι → ℕ → ℝ) (x y : ℝ)
    (w : SupplyWindow ι day) :
    windowEnergy (mixedYield g f x y) w = x * windowEnergy g w + y * windowEnergy f w := by
  have hp (a : ι) (i : ℕ) : cumEnergy (mixedYield g f x y a) i =
      x * cumEnergy (g a) i + y * cumEnergy (f a) i := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [prefix_succ, ih, prefix_succ, prefix_succ]
      unfold mixedYield
      ring
  rcases w with a | (⟨a, i, j⟩ | ⟨a, b, i, j⟩) <;>
    simp only [windowEnergy, hp] <;> ring

variable [Fintype ι] [Nonempty ι]

/-- Exact capital test for an existing store. When it passes, spend the first
floor on the first generator and the entire remainder on the second. -/
theorem mixed_budget_iff (hday : 0 < day)
    (hd : ∀ a k, k < day → 0 ≤ d a k)
    (hg : ∀ a k, k < day → 0 ≤ g a k)
    (hf : ∀ a k, k < day → 0 ≤ f a k) (reserve capacity K : ℝ) :
    let u := windowEnergy (day := day) g
    let v := windowEnergy (day := day) f
    let need := fun w : SupplyWindow ι day =>
      windowEnergy d w - storeCredit w * (capacity - reserve)
    (∃ x y : ℝ, x + y = K ∧ 0 ≤ x ∧ 0 ≤ y ∧
      AllOrders day reserve capacity d (mixedYield g f x y)) ↔
      compulsorySpend u v need K + compulsorySpend v u need K ≤ K ∧
      ∀ i, u i = v i → need i ≤ K * v i := by
  intro u v need
  have rows (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      AllOrders day reserve capacity d (mixedYield g f x y) ↔
        ∀ i, need i ≤ x * u i + y * v i := by
    have hm : ∀ a k, k < day → 0 ≤ mixedYield g f x y a k :=
      fun a k h => add_nonneg (mul_nonneg hx (hg a k h)) (mul_nonneg hy (hf a k h))
    have unitScale : plantOutput (mixedYield g f x y) 1 = mixedYield g f x y := by
      funext a k
      exact one_mul _
    simpa only [unitScale, one_mul, windowEnergy_mixedYield] using
      (allOrders_plant_iff (reserve := reserve) (capacity := capacity) hday hd hm
        (show (0 : ℝ) ≤ 1 from zero_le_one))
  constructor
  · rintro ⟨x, y, hs, hx, hy, h⟩
    obtain ⟨a, b, c⟩ := (split_rows_iff u v need hs).mp ⟨hx, hy, (rows x y hx hy).mp h⟩
    exact ⟨(add_le_add a b).trans_eq hs, c⟩
  · rintro ⟨h, ht⟩
    let x := compulsorySpend u v need K
    have hs : x + (K - x) = K := by ring
    obtain ⟨hx, hy, hw⟩ := (split_rows_iff u v need hs).mpr
      ⟨le_rfl, le_sub_iff_add_le'.mpr h, ht⟩
    exact ⟨x, K - x, hs, hx, hy, (rows x (K - x) hx hy).mpr hw⟩

end
end EnergyLib.Storage
