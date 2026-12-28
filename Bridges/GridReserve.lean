-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Foundations.Transmission
public import MathEconLibExamples.Energy.GridCuts

/-!
# Fixed reserve locations and redispatch over directed networks

Signed net needs and directed line capacities are in kW. Flows can change
after the outage but the installation cannot. Free curtailment, no losses.
MathEconLib provides the transshipment theorem and finite LP duality.
-/

@[expose] public noncomputable section
namespace EnergyLib.GridReserve

open EnergyLib.Foundations.Transmission
open MathEconLib.Examples.AidEntry
open MathEconLibExamples.GridCuts

variable {n m : ℕ}

/-- The native cut counts exports. Reverse arc arguments to count imports. -/
theorem incoming_eq (L : Fin n → Fin n → ℝ) (S : Finset (Fin n)) :
    incoming L S = cutCapacity n S (fun i j => L j i) := by
  simp only [incoming, cutCapacity, Finset.compl_eq_univ_sdiff]

theorem residual_iff (d x : Fin n → ℝ) (f : Fin n → Fin n → ℝ) (i : Fin n) :
    residual (d - x) f i ≤ 0 ↔ d i + netInjection n f i ≤ x i := by
  simp only [MathEconLib.Examples.AidEntry.residual, Pi.sub_apply, netInjection, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

variable (d : Fin m → Fin n → ℝ) (L : Fin m → Fin n → Fin n → ℝ)

/-- Install x once, then choose a feasible directed flow for each outage. -/
def Covers (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∀ w, ∃ f ∈ Set.Icc 0 (L w),
    ∀ i, d w i + netInjection n f i ≤ x i

/-- Uncovered need of a group before installing new local capacity. -/
def gap (w : Fin m) (S : Finset (Fin n)) : ℝ :=
  (∑ i ∈ S, d w i) - cutCapacity n S (fun i j => L w j i)

/-- Exact max-flow/min-cut test, including nonsingleton proper subsets. -/
theorem covers_iff (hL : ∀ w i j, 0 ≤ L w i j) (x : Fin n → ℝ) :
    Covers d L x ↔ (∀ i, 0 ≤ x i) ∧
      ∀ w S, gap d L w S ≤ ∑ i ∈ S, x i := by
  unfold Covers
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  have h := route_iff (L w) (d w - x) (hL w)
  simp only [residual_iff, Pi.sub_apply, Finset.sum_sub_distrib, incoming_eq] at h
  rw [h]
  apply forall_congr'
  intro S
  unfold gap
  constructor <;> intro a <;> linarith

/-- One kW of project i supplies exactly one kW at i in every scenario. -/
def sites (hL : ∀ w i j, 0 ≤ L w i j) : Grid (Fin m) (Fin n) (Fin n) where
  need := d
  line := L
  store := fun _ i j => if i = j then 1 else 0
  upgrade := fun _ _ _ _ => 0
  line_nonneg := hL
  store_nonneg := by intros; split <;> norm_num
  upgrade_nonneg := by intros; exact le_rfl

theorem secure_iff (hL : ∀ w i j, 0 ≤ L w i j) (x : Fin n → ℝ) :
    (sites d L hL).Secure x ↔ Covers d L x := by
  have cap (w : Fin m) : (sites d L hL).capacity x w = L w := by
    funext i j
    simp [Grid.capacity, sites]
  have load_eq (w : Fin m) : (sites d L hL).load x w = d w - x := by
    funext i
    simp [Grid.load, sites]
  simp only [Grid.Secure, Covers, cap, load_eq, residual_iff]

variable [NeZero m]

/-- Largest positive uncovered kW per member over all scenario cuts.
The empty group contributes zero under Lean's division convention. -/
def equalBlock : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin m × Finset (Fin n) => max 0 (gap d L p.1 p.2 / p.2.card))

theorem equalBlock_iff (hL : ∀ w i j, 0 ≤ L w i j) (b : ℝ) :
    equalBlock d L ≤ b ↔ 0 ≤ b ∧ Covers d L (fun _ => b) := by
  rw [equalBlock, Finset.sup'_le_iff, covers_iff d L hL]
  constructor
  · intro h
    have hb := (max_le_iff.mp (h (0, ∅) (Finset.mem_univ _))).1
    refine ⟨hb, fun _ => hb, ?_⟩
    intro w S
    by_cases he : S = ∅
    · simp [he, gap, cutCapacity]
    have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    have hd : gap d L w S / S.card ≤ b :=
      (max_le_iff.mp (h (w, S) (Finset.mem_univ _))).2
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm b] using (div_le_iff₀ hc).mp hd
  · rintro ⟨hb, _, h⟩ ⟨w, S⟩ _
    refine max_le hb ?_
    change gap d L w S / S.card ≤ b
    by_cases he : S = ∅
    · simpa [he] using hb
    have hc : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he)
    apply (div_le_iff₀ hc).mpr
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_comm b] using h w S

theorem equalBlock_least (hL : ∀ w i j, 0 ≤ L w i j) :
    IsLeast {b | 0 ≤ b ∧ Covers d L (fun _ => b)} (equalBlock d L) :=
  ⟨(equalBlock_iff d L hL _).mp le_rfl, fun _ hb => (equalBlock_iff d L hL _).mpr hb⟩

/-- Unrestricted siting also attains a minimum with matching cut prices.
The equal-block construction supplies feasibility even on disconnected grids. -/
theorem least_cost (hL : ∀ w i j, 0 ≤ L w i j) (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    ∃ x p, Covers d L x ∧ (sites d L hL).Prices c p ∧
      dotProduct c x = dotProduct (sites d L hL).deficit p ∧
      ∀ y, Covers d L y → dotProduct c x ≤ dotProduct c y := by
  have start := (secure_iff d L hL _).mpr (equalBlock_least d L hL).1.2
  obtain ⟨x, p, hx, hp, he, opt⟩ := Grid.minimum start hc
  exact ⟨x, p, (secure_iff d L hL x).mp hx, hp, he,
    fun y hy => opt y ((secure_iff d L hL y).mpr hy)⟩

end EnergyLib.GridReserve
