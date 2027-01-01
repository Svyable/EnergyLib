-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSizing
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Splitting renewable capacity across identical sites

Every site has the same per-unit yield trace, so service depends only on total
plant. The charge includes linear plant and storage prices, a shared quadratic
term, a quadratic term per site and a fee per connected site. These are supplied
planning costs in one currency, with no assumption about actual market prices.

The common and site-specific terms follow the averaging identity in Paper II,
§3.3 ("Independent copies") of the arithmetic tensor curve series. Here the
identity is finite algebra. We make no independence assumption about weather.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

variable {n m : ℕ} {p s r q f x B : ℝ}

/-- Full cost for site capacities z, usable storage B and n connections.
The fee applies even to a connection with zero installed capacity. -/
def siteCost (p s r q f : ℝ) (z : Fin n → ℝ) (B : ℝ) : ℝ :=
  p * (∑ i, z i) + s * (∑ i, z i) ^ 2 + r * (∑ i, z i ^ 2) + q * B + f * n

/-- Cost at equal split of total plant x. All sizing results require n positive. -/
def balancedCost (p s r q f : ℝ) (n : ℕ) (x B : ℝ) : ℝ :=
  p * x + (s + r / n) * x ^ 2 + q * B + f * n

/-- The exact excess over equal splitting. Only the local charge is diluted. -/
theorem siteCost_decomposition (hn : 0 < n) (z : Fin n → ℝ) (hz : ∑ i, z i = x) :
    siteCost p s r q f z B = balancedCost p s r q f n x B +
      r * ∑ i, (z i - x / n) ^ 2 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h : (∑ i, (z i - x / n) ^ 2) = (∑ i, z i ^ 2) - x ^ 2 / n := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, hz, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [siteCost, hz, h, balancedCost]
  ring

/-- A positive local charge forces equality of all capacities at minimum cost. -/
theorem siteCost_eq_iff (hn : 0 < n) (hr : 0 < r) (z : Fin n → ℝ) (hz : ∑ i, z i = x) :
    siteCost p s r q f z B = balancedCost p s r q f n x B ↔ ∀ i, z i = x / n := by
  rw [siteCost_decomposition hn z hz, add_eq_left, mul_eq_zero, or_iff_right hr.ne',
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp [sub_eq_zero]

/-- Put x/n on each site, including the zero-plant boundary. -/
theorem equalSites_attain (hn : 0 < n) (hx : 0 ≤ x) :
    (∀ _ : Fin n, 0 ≤ x / n) ∧ (∑ _ : Fin n, x / (n : ℝ)) = x ∧
    siteCost p s r q f (fun _ : Fin n => x / n) B = balancedCost p s r q f n x B := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (∑ _ : Fin n, x / (n : ℝ)) = x := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hn'.ne']
  refine ⟨fun _ => div_nonneg hx hn'.le, ht, ?_⟩
  rw [siteCost_decomposition hn _ ht]
  simp

private theorem countComparison (hn : 0 < n) (hm : 0 < m) :
    balancedCost p s r q f n x B ≤ balancedCost p s r q f m x B ↔
      0 ≤ ((m : ℝ) - n) * (f * n * m - r * x ^ 2) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_left (mul_pos hn' hm')]
  have h : (n : ℝ) * m * (balancedCost p s r q f m x B - balancedCost p s r q f n x B) =
      ((m : ℝ) - n) * (f * n * m - r * x ^ 2) := by
    unfold balancedCost
    field_simp
    ring
  rw [h]

/-- At fixed total plant and store, two marginal tests decide every positive
integer site count. Equality at an endpoint allows a tie with a neighbour. -/
theorem balancedCost_count_iff (hn : 0 < n) (hr : 0 ≤ r) (hf : 0 ≤ f) :
    (∀ m : ℕ, 0 < m → balancedCost p s r q f n x B ≤ balancedCost p s r q f m x B) ↔
      f * n * ((n : ℝ) - 1) ≤ r * x ^ 2 ∧ r * x ^ 2 ≤ f * n * ((n : ℝ) + 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    constructor
    · by_cases h1 : n = 1
      · subst n
        simpa using mul_nonneg hr (sq_nonneg x)
      have hm : 0 < n - 1 := by omega
      have step := (countComparison hn hm).mp (h _ hm)
      rw [Nat.cast_sub hn, Nat.cast_one, show (n : ℝ) - 1 - n = -1 by ring] at step
      linarith only [step]
    · have step := (countComparison hn (Nat.succ_pos n)).mp (h _ (Nat.succ_pos n))
      rw [Nat.cast_succ, add_sub_cancel_left, one_mul] at step
      exact sub_nonneg.mp step
  · rintro ⟨lo, hi⟩ m hm
    rw [countComparison hn hm]
    rcases lt_trichotomy m n with h | rfl | h
    · have hmn : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith only [hmn])
        (sub_nonpos.mpr ((mul_le_mul_of_nonneg_left (by linarith only [hmn] : (m : ℝ) ≤ n - 1)
          (mul_nonneg hf hn'.le)).trans lo))
    · simp
    · have hnm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
      exact mul_nonneg (by linarith only [hnm])
        (sub_nonneg.mpr (hi.trans (mul_le_mul_of_nonneg_left hnm (mul_nonneg hf hn'.le))))

end
end EnergyLib.Storage
