-- SPDX-License-Identifier: 0BSD
module
public import EnergyLib.Storage.DailyRefill
import Mathlib.Tactic.Linarith

/-! # Exact robust storage sizing for a rectangular uncertainty set -/
public section
namespace EnergyLib.Storage

/-- The full-start greedy rule works throughout the uncertainty box iff the
high-demand, low-refill corner fits. No forecast distribution is required. -/
theorem robust_refill_iff (n : ℕ) (reserve capacity : ℝ) (high low : ℕ → ℝ)
    (hd : ∀ k < n, 0 ≤ high k) (hr : ∀ k < n, 0 ≤ low k) :
    (∀ d r : ℕ → ℝ, (∀ k < n, 0 ≤ d k ∧ d k ≤ high k) → (∀ k < n, low k ≤ r k) →
      Supplies n reserve capacity capacity d r (fullestRefill d r)
        (spillState (surplus d r) capacity 0)) ↔
      reserve + maxDrawdown (surplus high low) n ≤ capacity := by
  constructor
  · intro h
    exact (exists_supplies_iff hd hr).mp
      ⟨_, _, _, h high low (fun k hk => ⟨hd k hk, le_rfl⟩) (fun _ _ => le_rfl)⟩
  · intro h d r hdem href
    have b := maxDrawdown_anti (net := surplus d r) (net' := surplus high low) n
      (fun k hk => sub_le_sub (href k hk) (hdem k hk).2)
    exact fullest_supplies (fun k hk => (hdem k hk).1)
      (fun k hk => (hr k hk).trans (href k hk))
      ((maxDrawdown_le_iff _ n _).mp (by linarith))

end EnergyLib.Storage
