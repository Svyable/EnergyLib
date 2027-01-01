-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSaturation

/-!
# When does the minimum battery also minimize cost?

Plant size `x` costs `p*x + a*x^2` and usable storage `B` costs `q*B`.
At the storage floor, a single tight window can certify global optimality.
The test prices the last unit of plant at its marginal cost `p + 2*a*x`.
The profiles, lossless storage and free curtailment are those of `AllOrders`.
-/

namespace EnergyLib.Storage

-- Reduce plant by q*t and add (m - A*t)*t storage. A slack window can
-- absorb a small loss. A tight window must be compensated by the added store.
private theorem window_step {D G c x B q m A : ℝ} (hG : 0 ≤ G) (hc : 0 ≤ c)
    (hq : 0 < q) (hA : 0 < A) (hf : D - c * B ≤ x * G)
    (htight : 0 < G → D - c * B = x * G → q * G < c * m) :
    ∃ b > 0, ∀ t : ℝ, 0 < t → t ≤ b → 0 ≤ m - A * t →
      D - c * (B + (m - A * t) * t) ≤ (x - q * t) * G := by
  rcases hG.eq_or_lt with hz | hg
  · refine ⟨1, zero_lt_one, fun t ht _ hr => ?_⟩
    rw [← hz, mul_zero] at hf ⊢
    linarith only [hf, mul_nonneg hc (mul_nonneg hr ht.le)]
  rcases hf.lt_or_eq with hs | he
  · have hqg := mul_pos hq hg
    refine ⟨(x * G - (D - c * B)) / (q * G), div_pos (sub_pos.mpr hs) hqg,
      fun t ht hb hr => ?_⟩
    linarith only [(le_div_iff₀ hqg).mp hb, mul_nonneg hc (mul_nonneg hr ht.le)]
  · have h := htight hg he
    have hc' : 0 < c := by
      rcases hc.eq_or_lt with hz | hpos
      · rw [← hz, zero_mul] at h
        exact False.elim ((mul_pos hq hg).not_ge h.le)
      · exact hpos
    have hca := mul_pos hc' hA
    refine ⟨(c * m - q * G) / (c * A), div_pos (sub_pos.mpr h) hca,
      fun t ht hb _ => ?_⟩
    linarith only [he, mul_le_mul_of_nonneg_right ((le_div_iff₀ hca).mp hb) ht.le]

variable {ι : Type*} [Fintype ι] [Nonempty ι] {day : ℕ}
  {d g : ι → ℕ → ℝ} {x B p a q : ℝ}

/-- A feasible floor design is cheapest exactly when the plant is zero or
some binding positive-yield window rules out a cheaper trade for storage.
A binding recurring day has zero storage credit, so it qualifies at any price. -/
public theorem floor_optimal_iff (hday : 0 < day)
    (hd : ∀ i k, k < day → 0 ≤ d i k) (hg : ∀ i k, k < day → 0 ≤ g i k)
    (hp : 0 < p) (ha : 0 ≤ a) (hq : 0 < q) (hx : 0 ≤ x)
    (hB : B = darkStorage day d g) (hf : AllOrders day 0 B d (plantOutput g x)) :
    (∀ y C : ℝ, 0 ≤ y → AllOrders day 0 C d (plantOutput g y) →
      p * x + a * x ^ 2 + q * B ≤ p * y + a * y ^ 2 + q * C) ↔
      x = 0 ∨ ∃ w : SupplyWindow ι day, 0 < windowEnergy g w ∧
        windowEnergy d w - storeCredit w * B = x * windowEnergy g w ∧
        storeCredit w * (p + 2 * a * x) ≤ q * windowEnergy g w := by
  have hm : 0 < p + 2 * a * x := by positivity
  constructor
  · intro hopt
    rcases hx.eq_or_lt with hz | hpos
    · exact Or.inl hz.symm
    right
    by_contra hnone
    have hw := (allOrders_plant_iff hday hd hg hx).mp hf
    simp only [sub_zero] at hw
    have hA : 0 < a * q + 1 := by positivity
    have hc (w : SupplyWindow ι day) : 0 ≤ storeCredit w := by
      cases w <;> simp [storeCredit]
    obtain ⟨b, hb⟩ := Classical.axiomOfChoice (fun w : SupplyWindow ι day =>
      window_step (m := p + 2 * a * x) (windowEnergy_nonneg hg w) (hc w) hq hA (hw w)
        (fun hG he => lt_of_not_ge fun hle => hnone ⟨w, hG, he, hle⟩))
    -- Finiteness lets one positive step work in every window simultaneously.
    let t := min (x / q) (min ((p + 2 * a * x) / (a * q + 1))
      (Finset.univ.inf' Finset.univ_nonempty b))
    have ht : 0 < t := by
      refine lt_min (div_pos hpos hq) (lt_min (div_pos hm hA) ?_)
      rw [Finset.lt_inf'_iff]
      exact fun w _ => (hb w).1
    have hy : 0 ≤ x - q * t := by
      have h : t ≤ x / q := min_le_left _ _
      linarith only [(le_div_iff₀ hq).mp h]
    have hr : 0 ≤ p + 2 * a * x - (a * q + 1) * t := by
      have h : t ≤ (p + 2 * a * x) / (a * q + 1) :=
        (min_le_right _ _).trans (min_le_left _ _)
      linarith only [(le_div_iff₀ hA).mp h]
    have hnew : AllOrders day 0 (B + (p + 2 * a * x - (a * q + 1) * t) * t)
        d (plantOutput g (x - q * t)) := by
      rw [allOrders_plant_iff hday hd hg hy, sub_zero]
      intro w
      exact (hb w).2 t ht ((min_le_right _ _).trans ((min_le_right _ _).trans
        (Finset.inf'_le b (Finset.mem_univ w)))) hr
    -- This perturbation reduces the bill by exactly q*t^2.
    linarith only [hopt _ _ hy hnew, mul_pos hq (mul_pos ht ht)]
  · intro h y C hy hnew
    have hCB : B ≤ C := by
      rw [hB]
      simpa only [sub_zero] using ((renewableSizing_iff hday hd hg).mp ⟨hy, hnew⟩).2.1
    rcases h with hz | ⟨w, hG, he, hprice⟩
    · rw [hz]
      linarith only [mul_nonneg hp.le hy, mul_nonneg ha (sq_nonneg y),
        mul_le_mul_of_nonneg_left hCB hq.le]
    have hw := (allOrders_plant_iff hday hd hg hy).mp hnew w
    rw [sub_zero] at hw
    have htrade : (x - y) * windowEnergy g w ≤ storeCredit w * (C - B) := by
      linarith only [hw, he]
    have hlinear : (p + 2 * a * x) * (x - y) ≤ q * (C - B) := by
      refine le_of_mul_le_mul_right ?_ hG
      linarith only [mul_le_mul_of_nonneg_left htrade hm.le,
        mul_le_mul_of_nonneg_right hprice (sub_nonneg.mpr hCB)]
    linarith only [hlinear, mul_nonneg ha (sq_nonneg (x - y))]

end EnergyLib.Storage
