-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSites
public import EnergyLib.Storage.RenewableSaturation
public import EnergyLib.Foundations.Planning

/-!
# Limits of cheap plant and site replication

The denominator E is a fixed positive amount of discounted energy delivered.
Only the cost terms of the site model are counted. The limiting experiment
allows an arbitrarily low positive linear plant price and arbitrarily many
sites. It does not assert either is available in practice.
-/

namespace EnergyLib.Storage

open EnergyLib.Foundations.Planning

variable {ι : Type*} [Fintype ι] [Nonempty ι] {day : ℕ} {d g : ι → ℕ → ℝ}
  {n : ℕ} {i : ι} {p s r q f B E : ℝ}

/-- A recurring day's energy balance, the largest dark demand and the first
site fee give simultaneous lower bounds, for every allocation and site count. -/
public theorem siteCost_lower_bound (hday : 0 < day)
    (hd : ∀ a j, j < day → 0 ≤ d a j) (hg : ∀ a j, j < day → 0 ≤ g a j)
    (hi : 0 < cumEnergy (g i) day) (hn : 0 < n)
    (hp : 0 ≤ p) (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 0 ≤ q) (hf : 0 ≤ f)
    {z : Fin n → ℝ} (hz : ∀ j, 0 ≤ z j)
    (hZ : AllOrders day 0 B d (plantOutput g (∑ j, z j))) :
    let μ := cumEnergy (d i) day / cumEnergy (g i) day
    p * μ + s * μ ^ 2 + q * darkStorage day d g + f ≤ siteCost p s r q f z B := by
  intro μ
  have hx : 0 ≤ ∑ j, z j := Finset.sum_nonneg fun j _ => hz j
  have hm : 0 ≤ μ := div_nonneg (windowEnergy_nonneg hd (.inl i)) hi.le
  have hl : μ ≤ ∑ j, z j := by
    apply (div_le_iff₀ hi).mpr
    simpa only [windowEnergy, storeCredit, zero_mul, sub_zero] using
      (allOrders_plant_iff hday hd hg hx).mp hZ (.inl i)
  have hb : darkStorage day d g ≤ B := by
    simpa only [sub_zero] using ((renewableSizing_iff hday hd hg).mp ⟨hx, hZ⟩).2.1
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold siteCost
  linarith only [mul_le_mul_of_nonneg_left hl hp,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm hl 2) hs,
    mul_nonneg hr (Finset.sum_nonneg (s := Finset.univ) fun j _ => sq_nonneg (z j)),
    mul_le_mul_of_nonneg_left hb hq, mul_le_mul_of_nonneg_left hn' hf]

/-- For a nonzero load and a fixed energy denominator, which obstructions
remain when the plant price can fall and the number of sites can grow?
The local quadratic coefficient may be arbitrarily large but fixed. -/
public theorem arbitrarily_low_unitCost_iff (hday : 0 < day)
    (hd : ∀ a j, j < day → 0 ≤ d a j) (hg : ∀ a j, j < day → 0 ≤ g a j)
    (hload : 0 < cumEnergy (d i) day)
    (hs : 0 ≤ s) (hr : 0 ≤ r) (hq : 0 < q) (hf : 0 ≤ f) (hE : 0 < E) :
    (∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (p : ℝ) (z : Fin n → ℝ) (B : ℝ),
      0 < n ∧ 0 < p ∧ (∀ j, 0 ≤ z j) ∧
      AllOrders day 0 B d (plantOutput g (∑ j, z j)) ∧
      levelizedCost (siteCost p s r q f z B) E < ε) ↔
    darkStorage day d g = 0 ∧ s = 0 ∧ f = 0 := by
  have dark (w : SupplyWindow ι day) :
      (if windowEnergy g w = 0 then windowEnergy d w else 0) ≤ darkStorage day d g :=
    Finset.le_sup' (fun v : SupplyWindow ι day =>
      if windowEnergy g v = 0 then windowEnergy d v else 0) (Finset.mem_univ w)
  constructor
  · intro cheap
    obtain ⟨m, _, z, _, _, _, hz, hZ, _⟩ := cheap 1 one_pos
    have hbal := ((renewableSizing_iff hday hd hg).mp
      ⟨Finset.sum_nonneg (fun j _ => hz j), hZ⟩).1
    have hi : 0 < cumEnergy (g i) day :=
      lt_of_le_of_ne (windowEnergy_nonneg hg (.inl i))
        (fun he => hload.not_ge (hbal i he.symm))
    have hD : 0 ≤ darkStorage day d g := by
      have h := dark (.inl i)
      rw [windowEnergy, ite_eq_right hi.ne'] at h
      exact h
    let μ := cumEnergy (d i) day / cumEnergy (g i) day
    have hm : 0 < μ := div_pos hload hi
    have lower : s * μ ^ 2 + q * darkStorage day d g + f ≤ 0 := by
      by_contra! h
      obtain ⟨n, p, w, B, hn, hp, hw, hW, hc⟩ := cheap _ (div_pos h hE)
      have hlt := (div_lt_div_iff_of_pos_right hE).mp hc
      have bound := siteCost_lower_bound hday hd hg hi hn hp.le hs hr hq.le hf hw hW
      linarith only [bound, hlt, mul_pos hp hm]
    have h₁ := mul_nonneg hs (sq_nonneg μ)
    have h₂ := mul_nonneg hq.le hD
    have hdark : q * darkStorage day d g = 0 := by linarith only [lower, h₁, h₂, hf]
    have hshared : s * μ ^ 2 = 0 := by linarith only [lower, h₁, h₂, hf]
    exact ⟨(mul_eq_zero.mp hdark).resolve_left hq.ne',
      (mul_eq_zero.mp hshared).resolve_right (pow_ne_zero _ hm.ne'),
      by linarith only [lower, h₁, h₂, hf]⟩
  · rintro ⟨hD, rfl, rfl⟩ ε hε
    let x := minimumPlant day d g 0
    have feasible : 0 ≤ x ∧ AllOrders day 0 0 d (plantOutput g x) := by
      rw [renewableSizing_iff hday hd hg, sub_zero]
      refine ⟨fun a ha => ?_, hD.le, le_rfl⟩
      have h := dark (.inl a)
      rw [windowEnergy, ite_eq_left ha, windowEnergy, hD] at h
      exact h
    have hx := feasible.1
    obtain ⟨n, hsize⟩ := exists_nat_gt ((x + r * x ^ 2) / (ε * E))
    have hn' : (0 : ℝ) < n := lt_of_le_of_lt (by positivity) hsize
    have hn : 0 < n := by exact_mod_cast hn'
    obtain ⟨hz, ht, hc⟩ := equalSites_attain (p := 1 / n) (s := 0) (r := r)
      (q := q) (f := 0) (B := 0) hn hx
    refine ⟨n, 1 / n, fun _ => x / n, 0, hn, by positivity, hz, ?_, ?_⟩
    · rw [ht]
      exact feasible.2
    · rw [levelizedCost, div_lt_iff₀ hE, hc, balancedCost,
        show 1 / (n : ℝ) * x + (0 + r / n) * x ^ 2 + q * 0 + 0 * n =
          (x + r * x ^ 2) / n by ring, div_lt_iff₀ hn']
      linarith only [(div_lt_iff₀ (mul_pos hε hE)).mp hsize]

end EnergyLib.Storage
