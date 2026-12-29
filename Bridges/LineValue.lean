-- SPDX-License-Identifier: 0BSD
module

public import GridReserve

/-!
# Value of one surviving directed upgrade versus local storage

Net demands already subtract existing supply. A line from a to b gains the
same t kW in every outage. The only other investment is s kW of deliverable
power at b. Both are divisible. Costs are for the same planning horizon.
-/

@[expose] public noncomputable section
namespace EnergyLib.GridReserve.LineValue

open EnergyLib.Foundations.Transmission

variable {m n : ℕ} (d : Fin m → Fin n → ℝ)
  (L : Fin m → Fin n → Fin n → ℝ) (a b : Fin n)

/-- Only one directed arc is upgraded. -/
def upgrade (t : ℝ) (w : Fin m) (i j : Fin n) : ℝ :=
  L w i j + if j = b then (if i = a then t else 0) else 0

/-- New firm local capacity, in deliverable kW. -/
def localBlock (s : ℝ) (i : Fin n) : ℝ := if i = b then s else 0

theorem gap_upgrade (w : Fin m) (S : Finset (Fin n)) (t : ℝ) :
    gap d (upgrade L a b t) w S =
      gap d L w S - (if b ∈ S then (if a ∈ S then 0 else t) else 0) := by
  have inner (i : Fin n) :
      (∑ j ∈ Finset.univ \ S, (if i = b then (if j = a then t else 0) else (0 : ℝ))) =
        if i = b then (if a ∈ S then 0 else t) else 0 := by
    by_cases hi : i = b <;> by_cases ha : a ∈ S <;> simp [hi, ha]
  simp only [gap, cutCapacity, upgrade, Finset.sum_add_distrib, inner,
    Finset.sum_ite_eq', sub_add_eq_sub_sub]

/-- A deficit outside the receiving site cannot be repaired by either option. -/
def ClearOutside : Prop :=
  ∀ w (S : Finset (Fin n)), b ∉ S → gap d L w S ≤ 0

variable [NeZero m]

/-- Maximum positive gap among groups containing b and including a exactly
when the flag is true. -/
def peak (both : Bool) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun p : Fin m × Finset (Fin n) =>
    if b ∈ p.2 ∧ decide (a ∈ p.2) = both then max 0 (gap d L p.1 p.2) else 0

theorem peak_le (both : Bool) (z : ℝ) :
    peak d L a b both ≤ z ↔ 0 ≤ z ∧ ∀ w (S : Finset (Fin n)), b ∈ S →
      decide (a ∈ S) = both → gap d L w S ≤ z := by
  rw [peak, Finset.sup'_le_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa using h (0, ∅) (Finset.mem_univ _)
    · intro w S hb ha
      have hp := h (w, S) (Finset.mem_univ _)
      have hh : max 0 (gap d L w S) ≤ z := by simpa [hb, ha] using hp
      exact (max_le_iff.mp hh).2
  · rintro ⟨hz, h⟩ ⟨w, S⟩ _
    split
    · rename_i hp
      exact max_le hz (h w S hp.1 hp.2)
    · exact hz

theorem peak_nonneg (both : Bool) : 0 ≤ peak d L a b both :=
  ((peak_le d L a b both _).mp le_rfl).1

/-- The exact pair of investment constraints after eliminating all flows. -/
theorem investment_iff (hL : ∀ w i j, 0 ≤ L w i j) {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    Covers d (upgrade L a b t) (localBlock b s) ↔
      ClearOutside d L b ∧ peak d L a b true ≤ s ∧ peak d L a b false ≤ s + t := by
  have hn : ∀ w i j, 0 ≤ upgrade L a b t w i j := by
    intro w i j
    apply add_nonneg (hL w i j)
    split_ifs <;> first | exact ht | exact le_rfl
  rw [covers_iff d _ hn, peak_le, peak_le]
  simp only [gap_upgrade, localBlock, Finset.sum_ite_eq']
  constructor
  · rintro ⟨hs, h⟩
    have hs' : 0 ≤ s := by simpa using hs b
    refine ⟨?_, ⟨hs', ?_⟩, add_nonneg hs' ht, ?_⟩
    · intro w S hb
      simpa [hb] using h w S
    · intro w S hb ha
      have hai : a ∈ S := by simpa using ha
      simpa [hb, hai] using h w S
    · intro w S hb ha
      have hai : a ∉ S := by simpa using ha
      simpa [hb, hai, sub_le_iff_le_add] using h w S
  · rintro ⟨ho, ⟨hs, u⟩, _, v⟩
    refine ⟨fun i => ?_, ?_⟩
    · split <;> first | exact hs | exact le_rfl
    · intro w S
      by_cases hb : b ∈ S
      · by_cases ha : a ∈ S
        · simpa [hb, ha] using u w S hb (by simp [ha])
        · simpa [hb, ha, sub_le_iff_le_add] using v w S hb (by simp [ha])
      · simpa [hb] using ho w S hb

/-- Least required storage at a given line size, assuming outside feasibility. -/
def storage (t : ℝ) : ℝ := max (peak d L a b true) (peak d L a b false - t)

/-- Last expansion at which full per-kW displacement is still exact. -/
def expiry : ℝ := max 0 (peak d L a b false - peak d L a b true)

theorem storage_le_iff (hL : ∀ w i j, 0 ≤ L w i j) (ho : ClearOutside d L b)
    {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    storage d L a b t ≤ s ↔ Covers d (upgrade L a b t) (localBlock b s) := by
  rw [investment_iff d L a b hL ht, storage, max_le_iff, sub_le_iff_le_add, and_iff_right ho]

theorem storage_least (hL : ∀ w i j, 0 ≤ L w i j) (ho : ClearOutside d L b)
    {t : ℝ} (ht : 0 ≤ t) :
    IsLeast {s | Covers d (upgrade L a b t) (localBlock b s)} (storage d L a b t) :=
  ⟨(storage_le_iff d L a b hL ho ht _).mp le_rfl,
    fun _ hs => (storage_le_iff d L a b hL ho ht _).mpr hs⟩

/-- Finite expansion displaces exactly min(t, expiry) kW. -/
theorem displacement {t : ℝ} (ht : 0 ≤ t) :
    storage d L a b 0 - storage d L a b t = min t (expiry d L a b) := by
  unfold storage expiry
  simp only [sub_zero]
  rcases le_total (peak d L a b false) (peak d L a b true) with h | h
  · rw [max_eq_left h, max_eq_left (by linarith : peak d L a b false - t ≤ peak d L a b true),
      max_eq_left (sub_nonpos.mpr h), min_eq_right ht, sub_self]
  · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
    rcases le_total t (peak d L a b false - peak d L a b true) with u | u
    · rw [min_eq_left u, max_eq_right (by linarith : peak d L a b true ≤ peak d L a b false - t)]
      ring
    · rw [min_eq_right u, max_eq_left (by linarith : peak d L a b false - t ≤ peak d L a b true)]

/-- Maximum all-in investment fee for t extra kW. -/
theorem fee_iff {t : ℝ} (ht : 0 ≤ t) (p fee : ℝ) :
    fee + p * storage d L a b t ≤ p * storage d L a b 0 ↔
      fee ≤ p * min t (expiry d L a b) := by
  rw [← displacement d L a b ht, mul_sub]
  constructor <;> intro h <;> linarith

/-- At a strictly positive storage price, extrapolating full savings is exact
through the endpoint and fails at every larger size. -/
theorem quote_iff {t p : ℝ} (ht : 0 ≤ t) (hp : 0 < p) :
    p * storage d L a b 0 - p * storage d L a b t = p * t ↔ t ≤ expiry d L a b := by
  rw [← mul_sub, displacement d L a b ht]
  constructor
  · intro h
    by_contra! hu
    rw [min_eq_right hu.le] at h
    exact (mul_lt_mul_of_pos_left hu hp).ne h
  · intro h
    rw [min_eq_left h]

theorem expired {t p : ℝ} (hp : 0 < p) (h : expiry d L a b < t) :
    p * storage d L a b 0 - p * storage d L a b t < p * t := by
  have ht := (le_max_left 0 (peak d L a b false - peak d L a b true)).trans h.le
  rw [← mul_sub, displacement d L a b ht, min_eq_right h.le]
  exact mul_lt_mul_of_pos_left h hp

/-- With a cap K and line unit cost q below storage price p, build to the
first of the cap and expiry. This maximizes savings before a fixed charge. -/
theorem best_size {t K p q : ℝ} (ht : 0 ≤ t) (hK : t ≤ K)
    (hq : 0 ≤ q) (hp : q ≤ p) :
    p * (storage d L a b 0 - storage d L a b t) - q * t ≤
      (p - q) * min K (expiry d L a b) := by
  rw [displacement d L a b ht]
  have h := mul_le_mul_of_nonneg_left
    (min_le_min hK (le_refl (expiry d L a b))) (sub_nonneg.mpr hp)
  have k := mul_le_mul_of_nonneg_left (min_le_left t (expiry d L a b)) hq
  linarith

/-- A strictly profitable positive line investment exists precisely when
the unit saving is positive and can recover the mobilization fee. -/
theorem build_iff {K p q F : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hf : 0 ≤ F) :
    (∃ t, 0 < t ∧ t ≤ K ∧
      F + q * t + p * storage d L a b t < p * storage d L a b 0) ↔
    q < p ∧ F < (p - q) * min K (expiry d L a b) := by
  constructor
  · rintro ⟨t, ht, hu, h⟩
    have hqp : q < p := by
      by_contra! hge
      have h₁ := mul_le_mul_of_nonneg_right hge ht.le
      have h₂ := mul_le_mul_of_nonneg_left (min_le_left t (expiry d L a b)) hp
      rw [← displacement d L a b ht.le] at h₂
      linarith
    exact ⟨hqp, by linarith [best_size d L a b ht.le hu hq hqp.le]⟩
  · rintro ⟨hqp, h⟩
    let t := min K (expiry d L a b)
    have ht : 0 < t := by
      by_contra! hle
      have bad := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hqp.le) hle
      change F < (p - q) * t at h
      linarith
    refine ⟨t, ht, min_le_left _ _, ?_⟩
    have he := displacement d L a b ht.le
    rw [min_eq_left (show t ≤ expiry d L a b from min_le_right _ _)] at he
    change F < (p - q) * t at h
    linarith [congrArg (fun z : ℝ => p * z) he]

end EnergyLib.GridReserve.LineValue
