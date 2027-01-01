-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Storage.BoxRefill
public import WaveLib.Seed.RedundantDrift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# How much capacity pays for a faulty sensor?

A nonnegative gain scales both the demand ceiling and the refill floor.
Three instruments measure it before dispatch. Two obey the affine drift
model and the third may report any trace. We measure extra capacity
against a planner who knows the gain but faces the same uncertainty box.
-/
@[expose] public noncomputable section
namespace EnergyLib.Storage.Metered
open WaveLib.Metrics.Drift

def Safe (n : ℕ) (high low : ℕ → ℝ) (reserve g C : ℝ) : Prop :=
  ∀ d r : ℕ → ℝ, (∀ k < n, 0 ≤ d k ∧ d k ≤ g * high k) → (∀ k < n, g * low k ≤ r k) →
    Supplies n reserve C C d r (fullestRefill d r) (spillState (surplus d r) C 0)

variable {n : ℕ} {high low : ℕ → ℝ} {reserve g C : ℝ}

/-- Scaling preserves an extremal interval even at zero gain. -/
theorem safe_iff (hd : ∀ k < n, 0 ≤ high k) (hr : ∀ k < n, 0 ≤ low k) (hg : 0 ≤ g) :
    Safe n high low reserve g C ↔ reserve + g * maxDrawdown (surplus high low) n ≤ C := by
  let net := surplus high low
  let scaled := surplus (fun k => g * high k) (fun k => g * low k)
  have hcum (i : ℕ) : cumEnergy scaled i = g * cumEnergy net i := by
    simp only [cumEnergy, scaled, net, surplus, Finset.mul_sum, mul_sub]
  have heq : maxDrawdown scaled n = g * maxDrawdown net n := by
    apply le_antisymm
    · apply (maxDrawdown_le_iff _ _ _).mpr
      intro i j hij hj
      rw [hcum, hcum, ← mul_sub]
      exact mul_le_mul_of_nonneg_left
        ((maxDrawdown_le_iff net n _).mp le_rfl i j hij hj) hg
    · obtain ⟨i, j, hij, hj, hw⟩ := maxDrawdown_attained net n
      rw [hw, mul_sub, ← hcum, ← hcum]
      exact (maxDrawdown_le_iff scaled n _).mp le_rfl i j hij hj
  refine (robust_refill_iff n reserve C (fun k => g * high k) (fun k => g * low k)
    (fun k hk => mul_nonneg hg (hd k hk)) (fun k hk => mul_nonneg hg (hr k hk))).trans ?_
  change reserve + maxDrawdown scaled n ≤ C ↔ reserve + g * maxDrawdown net n ≤ C
  rw [heq]

variable {N : ℕ} {t x : Fin N → ℝ} {ε W D : ℝ} {l r m : Fin N}

/-- Every compatible gain must be covered. No safe alternative for that
gain may save more than W units of capacity. -/
def Protected (n : ℕ) (high low : ℕ → ℝ) (reserve : ℝ) (t x : Fin N → ℝ) (ε W : ℝ)
    (install : (Fin N → ℝ) → (Fin N → ℝ) → (Fin N → ℝ) → ℝ) : Prop :=
  ∀ a b c g, ((Fits t x a ε g ∧ Fits t x b ε g) ∨
    (Fits t x a ε g ∧ Fits t x c ε g) ∨ (Fits t x b ε g ∧ Fits t x c ε g)) →
    Safe n high low reserve g (install a b c) ∧
    ∀ z, Safe n high low reserve g z → install a b c ≤ z + W

/-- A centered capacity rule gives the lower bound for any nonlinear planner.
Shifting the redundant gain estimate attains the exact premium. -/
theorem premium_iff (hd : ∀ k < n, 0 ≤ high k) (hr : ∀ k < n, 0 ≤ low k)
    (hD : maxDrawdown (surplus high low) n = D) (pos : 0 < D)
    (he : 0 ≤ ε) (hl : t l = 0) (ht : t r = 1)
    (hm : 0 ≤ t m ∧ t m ≤ 1) (hg : 0 < gap t x l r m)
    (hmax : ∀ i, 0 ≤ gap t x l r i ∧ gap t x l r i ≤ gap t x l r m) :
    (∃ install, Protected n high low reserve t x ε W install) ↔
      2 * D * (2 * ε / gap t x l r m) ≤ W := by
  have h2 : 0 < 2 * D := by positivity
  rw [mul_comm (2 * D), ← le_div_iff₀ h2, ← redundant_iff he hl ht hm hg hmax]
  have safe (s z : ℝ) (hs : 0 ≤ s) : Safe n high low reserve s z ↔ reserve + s * D ≤ z := by
    rw [safe_iff hd hr hs, hD]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun a b c => (2 * (f a b c - reserve) - W) / (2 * D), ?_⟩
    intro a b c s h
    have hs : 0 ≤ s := by rcases h with h | h | h <;> exact h.1.1
    obtain ⟨feas, cap⟩ := hf a b c s h
    have lo := (safe s _ hs).mp feas
    have hi := cap _ ((safe s _ hs).mpr le_rfl)
    rw [show (2 * (f a b c - reserve) - W) / (2 * D) - s =
        (2 * (f a b c - reserve) - W - s * (2 * D)) / (2 * D) by
          symm
          rw [sub_div, mul_div_cancel_right₀ _ h2.ne'],
        abs_div, abs_of_pos h2, div_le_div_iff_of_pos_right h2, abs_le]
    constructor <;> linarith
  · rintro ⟨d, hd'⟩
    refine ⟨fun a b c => reserve + d a b c * D + W / 2, ?_⟩
    intro a b c s h
    have hs : 0 ≤ s := by rcases h with h | h | h <;> exact h.1.1
    obtain ⟨lo, hi⟩ := abs_le.mp (hd' a b c s h)
    rw [← neg_div] at lo
    have a₁ := (div_le_iff₀ h2).mp lo
    have a₂ := (le_div_iff₀ h2).mp hi
    constructor
    · apply (safe s _ hs).mpr
      linarith
    · intro z hz
      linarith [(safe s z hs).mp hz]

end EnergyLib.Storage.Metered
