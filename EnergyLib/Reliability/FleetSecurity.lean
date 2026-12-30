-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Contingency
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# N−k reserve procurement with an exact continuous relaxation

The adversary may remove up to k units. Unit exposures, demand, pre-outage
available power and reserve use kW. A certificate consists of a subset and
a single cutoff. It permits ties, empty fleets and k above fleet size.
For physical interpretation exposures are nonnegative and the fleet total
does not exceed pre-outage availability. The algebra also admits signed
exposures. The reserve block itself is firm and fully deliverable.
There is no probability, transmission, duration or ramp assumption.
-/

@[expose] public section
namespace EnergyLib.Reliability.FleetSecurity

open EnergyLib.Foundations.Reliability

variable {ι : Type*} (p : ι → ℝ) (k : ℕ)

/-- Select every exposure strictly above t and possibly some ties.
An unused failure slot requires a zero cutoff. -/
def Certificate (s : Finset ι) (t : ℝ) : Prop :=
  s.card ≤ k ∧ 0 ≤ t ∧ (s.card = k ∨ t = 0) ∧
    (∀ i ∈ s, t ≤ p i) ∧ ∀ j ∉ s, p j ≤ t

/-- Full reserve coverage for every simultaneous failure of at most k units. -/
def Secure (d a r : ℝ) : Prop :=
  0 ≤ r ∧ ∀ s : Finset ι, s.card ≤ k → d ≤ a - (∑ i ∈ s, p i) + r

variable [Fintype ι]

/-- Scalar dual objective in kW. Only nonnegative thresholds are admissible. -/
noncomputable def thresholdCost (t : ℝ) : ℝ :=
  k * t + ∑ i, max 0 (p i - t)

/-- A maximizing outage admits a cutoff at zero or at a unit exposure.
The exchange proof also covers signed data and more slots than units. -/
theorem exists_certificate :
    ∃ s : Finset ι, ∃ t : ℝ, Certificate p k s t ∧ (t = 0 ∨ ∃ j, t = p j) := by
  classical
  let options := (Finset.univ : Finset ι).powerset.filter (fun s => s.card ≤ k)
  have hne : options.Nonempty := ⟨∅, by simp [options]⟩
  obtain ⟨s, hs, hm⟩ := Finset.exists_max_image options (fun s => ∑ i ∈ s, p i) hne
  have hk : s.card ≤ k := (Finset.mem_filter.mp hs).2
  have best (u : Finset ι) (hu : u.card ≤ k) : (∑ i ∈ u, p i) ≤ ∑ i ∈ s, p i :=
    hm u (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ u), hu⟩)
  let cuts := insert (0 : ℝ) ((Finset.univ \ s).image p)
  have hz : (0 : ℝ) ∈ cuts := Finset.mem_insert_self _ _
  obtain ⟨t, ht, hub⟩ := Finset.exists_max_image cuts (fun z => z) ⟨0, hz⟩
  have ht0 : 0 ≤ t := hub 0 hz
  have hout (j : ι) (hj : j ∉ s) : p j ≤ t :=
    hub (p j) (Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩, rfl⟩))
  rcases Finset.mem_insert.mp ht with h | h
  · subst t
    refine ⟨s, 0, ⟨hk, le_rfl, Or.inr rfl, ?_, hout⟩, Or.inl rfl⟩
    intro i hi
    have hdrop := best (s.erase i) (le_trans Finset.card_erase_le hk)
    linarith [Finset.add_sum_erase s p hi]
  · obtain ⟨j, hj, he⟩ := Finset.mem_image.mp h
    have hj' := (Finset.mem_sdiff.mp hj).2
    refine ⟨s, t, ⟨hk, ht0, ?_, ?_, hout⟩, Or.inr ⟨j, he.symm⟩⟩
    · rcases hk.eq_or_lt with hfull | hslack
      · exact Or.inl hfull
      · have hadd := best (insert j s) (by rw [Finset.card_insert_of_notMem hj']; exact hslack)
        rw [Finset.sum_insert hj'] at hadd
        exact Or.inr (by linarith)
    · intro i hi
      have hn : j ∉ s.erase i := fun hji => hj' (Finset.mem_of_mem_erase hji)
      have hswap := best (insert j (s.erase i)) (by
        rw [Finset.card_insert_of_notMem hn, Finset.card_erase_add_one hi]
        exact hk)
      rw [Finset.sum_insert hn] at hswap
      linarith [Finset.add_sum_erase s p hi]

/-- The two terms of the dual charge exactly for the selected units. -/
theorem loss_eq_threshold {s : Finset ι} {t : ℝ} (h : Certificate p k s t) :
    (∑ i ∈ s, p i) = thresholdCost p k t := by
  have hs : (∑ i ∈ s, max 0 (p i - t)) = ∑ i, max 0 (p i - t) :=
    Finset.sum_subset (Finset.subset_univ s) (fun j _ hj =>
      max_eq_left (sub_nonpos.mpr (h.2.2.2.2 j hj)))
  have he : (∑ i ∈ s, max 0 (p i - t)) = ∑ i ∈ s, (p i - t) :=
    Finset.sum_congr rfl (fun i hi => max_eq_right (sub_nonneg.mpr (h.2.2.2.1 i hi)))
  rw [thresholdCost, ← hs, he, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  rcases h.2.2.1 with hc | hz
  · rw [hc]
    ring
  · simp [hz]

/-- A fractional disruption spends x_i slots on unit i and removes x_i p_i.
Any admissible threshold bounds the total, even before choosing an optimum. -/
theorem fractional_le_threshold (x : ι → ℝ) (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1)
    (hb : (∑ i, x i) ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i, x i * p i) ≤ thresholdCost p k t := by
  have unitBound (i : ι) : x i * p i ≤ x i * t + max 0 (p i - t) := by
    rcases le_total (p i) t with h | h
    · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_left h (hx i).1) (le_max_left _ _)
    · rw [max_eq_right (sub_nonneg.mpr h)]
      linarith [mul_le_mul_of_nonneg_right (hx i).2 (sub_nonneg.mpr h)]
  calc
    _ ≤ ∑ i, (x i * t + max 0 (p i - t)) := Finset.sum_le_sum (fun i _ => unitBound i)
    _ ≤ thresholdCost p k t := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, thresholdCost]
      exact add_le_add (mul_le_mul_of_nonneg_right hb ht) le_rfl

/-- Integral disruptions are a special case of fractional disruptions. -/
theorem loss_le_threshold (s : Finset ι) (hk : s.card ≤ k) {t : ℝ} (ht : 0 ≤ t) :
    (∑ i ∈ s, p i) ≤ thresholdCost p k t := by
  classical
  let x : ι → ℝ := fun i => if i ∈ s then 1 else 0
  have hx (i : ι) : 0 ≤ x i ∧ x i ≤ 1 := by
    unfold x
    split <;> norm_num
  have hb : (∑ i, x i) ≤ k := by
    have he : (∑ i, x i) = ∑ _i ∈ s, (1 : ℝ) :=
      Finset.sum_ite_mem_eq s (fun _ => (1 : ℝ))
    rw [he, Finset.sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast hk
  have he : (∑ i, x i * p i) = ∑ i ∈ s, p i := by
    simp only [x, ite_mul, one_mul, zero_mul, Finset.sum_ite_mem_eq]
  rw [← he]
  exact fractional_le_threshold p k x hx hb ht

/-- A single certified outage attains the maximum even against a fractional adversary.
Its threshold attains the minimum over the whole continuous dual. -/
theorem exact_relaxation :
    ∃ s : Finset ι, ∃ t : ℝ, Certificate p k s t ∧
      (∑ i ∈ s, p i) = thresholdCost p k t ∧
      (∀ x : ι → ℝ, (∀ i, 0 ≤ x i ∧ x i ≤ 1) → (∑ i, x i) ≤ k →
        (∑ i, x i * p i) ≤ ∑ i ∈ s, p i) ∧
      ∀ u : ℝ, 0 ≤ u → thresholdCost p k t ≤ thresholdCost p k u := by
  obtain ⟨s, t, h, _⟩ := exists_certificate p k
  have he := loss_eq_threshold p k h
  refine ⟨s, t, h, he, ?_, ?_⟩
  · intro x hx hb
    rw [he]
    exact fractional_le_threshold p k x hx hb h.2.1
  · intro u hu
    rw [← he]
    exact loss_le_threshold p k s h.1 hu

/-- Eliminate all outage subsets from the reserve test. It suffices to test zero
and the individual exposures as candidate nonnegative thresholds. -/
theorem secure_iff_threshold (d a r : ℝ) :
    Secure p k d a r ↔ ∃ t : ℝ, 0 ≤ t ∧ (t = 0 ∨ ∃ j, t = p j) ∧
      reserveRequirement d a (thresholdCost p k t) ≤ r := by
  constructor
  · rintro ⟨hr, h⟩
    obtain ⟨s, t, hc, hcand⟩ := exists_certificate p k
    refine ⟨t, hc.2.1, hcand, ?_⟩
    rw [← loss_eq_threshold p k hc, reserve_covers_iff]
    exact ⟨hr, h s hc.1⟩
  · rintro ⟨t, ht, _, h⟩
    obtain ⟨hr, hc⟩ := (reserve_covers_iff ..).mp h
    refine ⟨hr, ?_⟩
    intro s hs
    linarith [loss_le_threshold p k s hs ht]

/-- The native single-scenario reserve formula evaluated at the certificate
is the exact minimum over all simultaneous outages. -/
theorem least_reserve (d a : ℝ) {s : Finset ι} {t : ℝ} (h : Certificate p k s t) :
    IsLeast {r | Secure p k d a r} (reserveRequirement d a (∑ i ∈ s, p i)) := by
  constructor
  · obtain ⟨hr, hc⟩ := (reserve_covers_iff d a (∑ i ∈ s, p i) _).mp le_rfl
    refine ⟨hr, ?_⟩
    intro u hu
    have hb := loss_le_threshold p k u hu h.2.1
    rw [← loss_eq_threshold p k h] at hb
    linarith
  · intro r hr
    change Secure p k d a r at hr
    exact (reserve_covers_iff ..).mpr ⟨hr.1, hr.2 s h.1⟩

/-- Four units rated 40, 25, 25 and 10 kW. Either middle unit may tie for
second place. Demand 90 kW leaves 10 kW spare before the 65 kW loss. -/
theorem tied_fleet :
    IsLeast {r | Secure (fun i : Fin 4 => if i = 0 then 40 else if i = 3 then 10 else 25)
      2 90 100 r} 55 := by
  let p : Fin 4 → ℝ := fun i => if i = 0 then 40 else if i = 3 then 10 else 25
  have h : Certificate p 2 {0, 1} 25 := by
    refine ⟨by decide, by norm_num, Or.inl (by decide), ?_, ?_⟩
    · intro i hi
      fin_cases i <;> norm_num [p] at *
    · intro i hi
      fin_cases i <;> norm_num [p] at *
  have res := least_reserve p 2 90 100 h
  have he : reserveRequirement 90 100 (∑ i ∈ ({0, 1} : Finset (Fin 4)), p i) = 55 := by
    norm_num [p, reserveRequirement, max_def]
  rw [he] at res
  exact res

end EnergyLib.Reliability.FleetSecurity
