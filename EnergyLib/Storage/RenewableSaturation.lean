-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.RenewableSizing

/-!
# When does additional generation stop saving storage?

The largest demand in a zero-yield interval is the absolute storage floor. If no
recurring day is both unproductive and hungry, a finite plant attains that floor.
Above it, *every* strictly larger installation allows a strictly smaller store.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι] {day : ℕ}
  {demand generation : ι → ℕ → ℝ} {reserve capacity x y : ℝ}

/-- Largest demand with no yield. A whole day is also a within-day interval. -/
def darkStorage (day : ℕ) (d g : ι → ℕ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun w : SupplyWindow ι day =>
    if windowEnergy g w = 0 then windowEnergy d w else 0)

/-- Separate permanent daily deficits from short dark intervals. -/
theorem zeroYield_iff (d g : ι → ℕ → ℝ) (B : ℝ) :
    (∀ w : SupplyWindow ι day, windowEnergy g w = 0 →
      windowEnergy d w ≤ storeCredit w * B) ↔
      (∀ a, cumEnergy (g a) day = 0 → cumEnergy (d a) day ≤ 0) ∧ darkStorage day d g ≤ B := by
  rw [darkStorage, Finset.sup'_le_iff]
  constructor
  · intro h
    have hb : 0 ≤ B := by
      obtain ⟨a⟩ := ‹Nonempty ι›
      simpa [windowEnergy, storeCredit] using h (.inr (.inl (a, 0, 0)))
    refine ⟨fun a => ?_, fun w _ => ?_⟩
    · simpa [windowEnergy, storeCredit] using h (.inl a)
    · split_ifs with hz
      · have hw := h w hz
        cases w <;> simp only [storeCredit, zero_mul, one_mul] at hw <;> linarith
      · exact hb
  · rintro ⟨hb, h⟩ (a | w) hz
    · rw [storeCredit, zero_mul]
      exact hb a hz
    · have hw := h (.inr w) (Finset.mem_univ _)
      rw [ite_eq_left hz] at hw
      rw [storeCredit, one_mul]
      exact hw

/-- The feasible design region with no backup purchases. This includes both
endpoints, so setting usable capacity to `darkStorage` gives the first plant
size after which added generation can never reduce the store. -/
theorem renewableSizing_iff (hday : 0 < day)
    (hd : ∀ a k, k < day → 0 ≤ demand a k)
    (hg : ∀ a k, k < day → 0 ≤ generation a k) :
    (0 ≤ x ∧ AllOrders day reserve capacity demand (plantOutput generation x)) ↔
      (∀ a, cumEnergy (generation a) day = 0 → cumEnergy (demand a) day ≤ 0) ∧
      darkStorage day demand generation ≤ capacity - reserve ∧
      minimumPlant day demand generation (capacity - reserve) ≤ x := by
  rw [allOrders_minimumPlant_iff hday hd hg, zeroYield_iff, and_assoc]

/-- If and only if a store has room beyond the dark floor, every increase in
generation size permits a strict reduction in capacity. The reserve stays fixed. -/
theorem morePlant_saves_storage_iff (hday : 0 < day)
    (hd : ∀ a k, k < day → 0 ≤ demand a k)
    (hg : ∀ a k, k < day → 0 ≤ generation a k) (hx : 0 ≤ x) (hxy : x < y)
    (h : AllOrders day reserve capacity demand (plantOutput generation x)) :
    (∃ C < capacity, AllOrders day reserve C demand (plantOutput generation y)) ↔
      darkStorage day demand generation < capacity - reserve := by
  have hy := hx.trans hxy.le
  constructor
  · rintro ⟨C, hC, hf⟩
    have hb := ((renewableSizing_iff hday hd hg).mp ⟨hy, hf⟩).2.1
    linarith only [hb, hC]
  · intro hs
    have hw := (allOrders_plant_iff hday hd hg hx).mp h
    let gap (w : SupplyWindow ι day) := windowEnergy demand w - y * windowEnergy generation w
    have improve (w : SupplyWindow ι day) : gap w < capacity - reserve := by
      dsimp only [gap]
      rcases (windowEnergy_nonneg hg w).eq_or_lt with hz | hp
      · have hz' := Finset.le_sup' (fun u : SupplyWindow ι day =>
          if windowEnergy generation u = 0 then windowEnergy demand u else 0) (Finset.mem_univ w)
        change (if windowEnergy generation w = 0 then windowEnergy demand w else 0) ≤
          darkStorage day demand generation at hz'
        rw [ite_eq_left hz.symm] at hz'
        rw [← hz, mul_zero, sub_zero]
        exact hz'.trans_lt hs
      · have hw' := hw w
        have lt := mul_lt_mul_of_pos_right hxy hp
        have h0 : 0 ≤ capacity - reserve := by
          obtain ⟨a⟩ := ‹Nonempty ι›
          simpa [windowEnergy, storeCredit] using hw (.inr (.inl (a, 0, 0)))
        cases w <;> simp only [storeCredit, zero_mul, one_mul] at hw' <;> linarith
    obtain ⟨w, _, he⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty gap
    refine ⟨reserve + gap w, by linarith only [improve w], ?_⟩
    rw [allOrders_plant_iff hday hd hg hy, add_sub_cancel_left]
    rintro (a | u)
    · simpa only [storeCredit, zero_mul] using (hw (.inl a)).trans (mul_le_mul_of_nonneg_right hxy.le
        (windowEnergy_nonneg hg (.inl a)))
    · have hu := Finset.le_sup' gap (Finset.mem_univ (.inr u))
      rw [he] at hu
      rw [storeCredit, one_mul]
      dsimp only [gap] at hu ⊢
      linarith only [hu]

end
end EnergyLib.Storage
