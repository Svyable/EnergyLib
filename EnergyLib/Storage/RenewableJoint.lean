-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSites
public import EnergyLib.Storage.RenewablePrice
import Mathlib.Tactic.FieldSimp

/-!
# Certifying the site count with endogenous plant and storage

A cheaper design at any different count would give a cheaper equal-split design
at an adjacent count, by interpolation of feasible totals and convexity of x²/n.
The comparison at each count allows *both* plant size and battery to change.
-/

namespace EnergyLib.Storage

variable {n m k : ℕ} {x y B C p s r q f : ℝ}

private theorem perspective_le {u v N M : ℝ} (hu : 0 ≤ u) (hv : 0 < v)
    (hN : 0 < N) (hM : 0 < M) :
    (u*x + v*y)^2 / (u*N + v*M) ≤ u * (x^2 / N) + v * (y^2 / M) := by
  have hd := add_pos_of_nonneg_of_pos (mul_nonneg hu hN.le) (mul_pos hv hM)
  field_simp
  linarith only [mul_nonneg (mul_nonneg hu hv.le) (sq_nonneg (M*x - N*y))]

private theorem balancedCost_interp {u v : ℝ} (hn : 0 < n) (hm : 0 < m)
    (hu : 0 ≤ u) (hv : 0 < v) (huv : u + v = 1) (hk : (k : ℝ) = u*n + v*m)
    (hs : 0 ≤ s) (hr : 0 ≤ r) :
    balancedCost p s r q f k (u*x + v*y) (u*B + v*C) ≤
      u * balancedCost p s r q f n x B + v * balancedCost p s r q f m y C := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hpersp := perspective_le (x := x) (y := y) hu hv hn' hm'
  have hsquare : (u*x + v*y)^2 ≤ u*x^2 + v*y^2 := by
    linarith only [mul_nonneg (mul_nonneg hu hv.le) (sq_nonneg (x-y)),
      congrArg (fun z => z * (u*x^2 + v*y^2)) huv]
  unfold balancedCost
  rw [hk]
  simp only [div_eq_mul_inv] at hpersp ⊢
  linarith only [mul_le_mul_of_nonneg_left hsquare hs, mul_le_mul_of_nonneg_left hpersp hr]

private theorem adjacent_blend (hn : 0 < n) (hm : 0 < m) (hne : n ≠ m) :
    ∃ (k : ℕ) (u v : ℝ), 0 < k ∧ k ≤ n+1 ∧ n ≤ k+1 ∧
      0 ≤ u ∧ 0 < v ∧ u + v = 1 ∧ (k : ℝ) = u*n + v*m := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hl : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    have hp : 0 < (m : ℝ) - n := by linarith only [hl]
    let v := 1 / ((m : ℝ) - n)
    have hv : v ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hl])
    refine ⟨n+1, 1-v, v, by omega, le_rfl, by omega, sub_nonneg.mpr hv,
      div_pos one_pos hp, sub_add_cancel _ _, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [show v * ((m : ℝ) - n) = 1 from div_mul_cancel₀ _ hp.ne']
  · have hl : (m : ℝ) + 1 ≤ n := by exact_mod_cast h
    have hp : 0 < (n : ℝ) - m := by linarith only [hl]
    let v := 1 / ((n : ℝ) - m)
    have hv : v ≤ 1 := (div_le_iff₀ hp).mpr (by linarith only [hl])
    refine ⟨n-1, 1-v, v, by omega, by omega, by omega, sub_nonneg.mpr hv,
      div_pos one_pos hp, sub_add_cancel _ _, ?_⟩
    rw [Nat.cast_sub hn, Nat.cast_one]
    linarith only [show v * ((n : ℝ) - m) = 1 from div_mul_cancel₀ _ hp.ne']

variable {ι : Type*} {day : ℕ} {d g : ι → ℕ → ℝ}

private theorem service_interp (hday : 0 < day)
    (hd : ∀ i j, j < day → 0 ≤ d i j) (hg : ∀ i j, j < day → 0 ≤ g i j)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hX : AllOrders day 0 B d (plantOutput g x))
    (hY : AllOrders day 0 C d (plantOutput g y))
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (huv : u + v = 1) :
    AllOrders day 0 (u*B + v*C) d (plantOutput g (u*x + v*y)) := by
  rw [allOrders_plant_iff hday hd hg (by positivity : 0 ≤ u*x + v*y), sub_zero]
  intro w
  have hw := (allOrders_plant_iff hday hd hg hx).mp hX w
  have hw' := (allOrders_plant_iff hday hd hg hy).mp hY w
  rw [sub_zero] at hw hw'
  linarith only [mul_le_mul_of_nonneg_left hw hu, mul_le_mul_of_nonneg_left hw' hv.le,
    congrArg (fun z => z * windowEnergy d w) huv]

/-- No finite upper bound on the number of sites, or even a finite day menu,
is needed. Test all feasible totals and batteries at the current count and
each positive neighbour. This rules out cheaper *arbitrary* site allocations. -/
public theorem siteCost_global_iff_neighbors (hday : 0 < day)
    (hd : ∀ i j, j < day → 0 ≤ d i j) (hg : ∀ i j, j < day → 0 ≤ g i j)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hn : 0 < n) (hx : 0 ≤ x)
    (hX : AllOrders day 0 B d (plantOutput g x)) :
    (∀ m : ℕ, 0 < m → ∀ (z : Fin m → ℝ) (C : ℝ), (∀ i, 0 ≤ z i) →
      AllOrders day 0 C d (plantOutput g (∑ i, z i)) →
      balancedCost p s r q f n x B ≤ siteCost p s r q f z C) ↔
    (∀ k : ℕ, 0 < k → k ≤ n+1 → n ≤ k+1 → ∀ y C : ℝ, 0 ≤ y →
      AllOrders day 0 C d (plantOutput g y) →
      balancedCost p s r q f n x B ≤ balancedCost p s r q f k y C) := by
  constructor
  · intro opt k hk _ _ y C hy hY
    obtain ⟨hpos, hsum, hcost⟩ := equalSites_attain (p := p) (s := s) (r := r)
      (q := q) (f := f) (B := C) hk hy
    rw [← hcost]
    apply opt k hk _ C hpos
    rwa [hsum]
  · intro test m hm z C hz hY
    let y := ∑ i, z i
    have hy : 0 ≤ y := Finset.sum_nonneg fun i _ => hz i
    rw [siteCost_decomposition hm z (rfl : ∑ i, z i = y)]
    apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hr
      (Finset.sum_nonneg fun i _ => sq_nonneg _)))
    by_cases he : n = m
    · exact test m hm (by omega) (by omega) y C hy hY
    obtain ⟨k, u, v, hk, hkn, hnk, hu, hv, huv, hblend⟩ := adjacent_blend hn hm he
    have hf := service_interp hday hd hg hx hy hX hY hu hv huv
    have htest := test k hk hkn hnk _ _ (by positivity) hf
    have hle := htest.trans (balancedCost_interp hn hm hu hv huv hblend hs hr)
    apply le_of_mul_le_mul_left _ hv
    linarith only [hle, congrArg (fun t => t * balancedCost p s r q f n x B) huv]

/-- At the smallest battery, a tight window replaces reoptimization at the
current site count. Only the two adjacent positive counts remain to check. -/
public theorem floor_global_iff [Fintype ι] [Nonempty ι] (hday : 0 < day)
    (hd : ∀ i j, j < day → 0 ≤ d i j) (hg : ∀ i j, j < day → 0 ≤ g i j)
    (hp : 0 < p) (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 0 < q) (hn : 0 < n) (hx : 0 ≤ x)
    (hB : B = darkStorage day d g) (hX : AllOrders day 0 B d (plantOutput g x)) :
    (∀ m : ℕ, 0 < m → ∀ (z : Fin m → ℝ) (C : ℝ), (∀ i, 0 ≤ z i) →
      AllOrders day 0 C d (plantOutput g (∑ i, z i)) →
      balancedCost p s r q f n x B ≤ siteCost p s r q f z C) ↔
    (x = 0 ∨ ∃ w : SupplyWindow ι day, 0 < windowEnergy g w ∧
      windowEnergy d w - storeCredit w * B = x * windowEnergy g w ∧
      storeCredit w * (p + 2 * (s + r / n) * x) ≤ q * windowEnergy g w) ∧
    (∀ k : ℕ, 0 < k → (k + 1 = n ∨ k = n + 1) → ∀ y C : ℝ, 0 ≤ y →
      AllOrders day 0 C d (plantOutput g y) →
      balancedCost p s r q f n x B ≤ balancedCost p s r q f k y C) := by
  have ha : 0 ≤ s + r / n := by positivity
  rw [siteCost_global_iff_neighbors hday hd hg hs hr hn hx hX,
    ← floor_optimal_iff hday hd hg hp ha hq hx hB hX]
  constructor
  · intro test
    refine ⟨fun y C hy hY => ?_, fun k hk hnear => test k hk (by omega) (by omega)⟩
    exact le_of_add_le_add_right (test n hn (by omega) (by omega) y C hy hY)
  · rintro ⟨fixed, near⟩ k hk hk₁ hk₂ y C hy hY
    by_cases he : k = n
    · subst k
      exact add_le_add_left (fixed y C hy hY) _
    exact near k hk (by omega) y C hy hY

end EnergyLib.Storage
