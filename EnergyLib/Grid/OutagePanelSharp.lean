-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.OutagePanel

/-!
# Every outage in a panel can be necessary

On n isolated buses with no base demand, event r adds 2n − r on any r buses.
At common allowance 2n − 2r, event r forces r² units of excess and is
uniquely worst. Only one event can occur. All data and separating allowances
are nonnegative. The lower bound counts distinct realized event sets.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid.Contingencies.Sharp

open Finset

variable {n : ℕ}

/-- With zero ratings and zero damage the only feasible routing is zero. -/
theorem isolated_iff (shock : Fin n → Fin n → ℝ) (F : Finset (Fin n)) (b L : ℝ) :
    Meets 0 0 shock 0 F b L ↔ excess (postD 0 shock F) 0 b ≤ L := by
  have hC : postC (0 : Fin n → Fin n → ℝ) 0 F = 0 := by
    funext u i
    simp [postC]
  unfold Meets
  rw [hC]
  constructor
  · rintro ⟨f, hf, he⟩
    have h : f = 0 := le_antisymm hf.2 hf.1
    rwa [h] at he
  · exact fun h => ⟨0, ⟨le_rfl, le_rfl⟩, h⟩

/-- A flat shock on S contributes once per affected bus. -/
theorem flat_excess (S : Finset (Fin n)) (a b : ℝ) (hb : 0 ≤ b) :
    excess (fun i => if i ∈ S then a else 0) 0 b =
      (S.card : ℝ) * max 0 (a - b) := by
  unfold excess
  let f (i : Fin n) := max 0 (residual (fun j => if j ∈ S then a else 0) 0 i - b)
  change (∑ i, f i) = _
  rw [← sum_subset (f := f) (subset_univ S) (fun i _ hi => by
    simp [f, residual, hi, max_eq_left (neg_nonpos.mpr hb)])]
  calc
    _ = ∑ _i ∈ S, max 0 (a - b) :=
      sum_congr rfl fun i hi => by simp [f, residual, hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- At allowance 2n − 2r every competing size s loses strictly to r. -/
theorem strict_peak {r s : ℝ} (hr : 0 < r) (hs : s ≠ r) :
    s * max 0 (2 * r - s) < r ^ 2 := by
  rcases le_total (2 * r - s) 0 with h | h
  · rw [max_eq_left h, mul_zero]
    exact sq_pos_of_ne_zero hr.ne'
  · rw [max_eq_right h]
    nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr hs)]

/-- The n-bus upper bound is sharp even for one nonnegative shock at a time. -/
theorem panel_lower_bound (n : ℕ) :
    ∃ shock : Fin n → Fin n → ℝ, 0 ≤ shock ∧
      ∀ P : Finset (Finset (Fin n)), ExactPanel 0 0 shock 0 1 P → n ≤ P.card := by
  have supports (j : Fin n) : ∃ S : Finset (Fin n), S.card = j.val + 1 := by
    obtain ⟨S, _, h⟩ := exists_subset_card_eq
      (show j.val + 1 ≤ (univ : Finset (Fin n)).card by simpa using j.isLt)
    exact ⟨S, h⟩
  let S (j : Fin n) := (supports j).choose
  have hS (j : Fin n) : (S j).card = j.val + 1 := (supports j).choose_spec
  let size (j : Fin n) : ℝ := ↑(j.val + 1)
  have bound (j : Fin n) : size j ≤ n := Nat.cast_le.mpr (show j.val + 1 ≤ n from j.isLt)
  let shock (j i : Fin n) : ℝ := if i ∈ S j then 2 * (n : ℝ) - size j else 0
  refine ⟨shock, ?_, fun P hP => ?_⟩
  · intro j i
    change 0 ≤ if i ∈ S j then 2 * (n : ℝ) - size j else 0
    split
    · linarith only [bound j, show 0 ≤ (n : ℝ) from Nat.cast_nonneg n]
    · exact le_rfl
  have required (j : Fin n) : ({j} : Finset (Fin n)) ∈ P := by
    let r := size j
    let b : ℝ := 2 * (n : ℝ) - 2 * r
    have hr : 0 < r := Nat.cast_pos.mpr (Nat.succ_pos j.val)
    have hb : 0 ≤ b := by
      dsimp [b, r]
      linarith only [bound j]
    let cost (F : Finset (Fin n)) := excess (postD 0 shock F) 0 b
    have empty_cost : cost ∅ = 0 := by
      simp [cost, excess, postD, residual, max_eq_left (neg_nonpos.mpr hb)]
    have single_cost (t : Fin n) : cost {t} = size t * max 0 (2 * r - size t) := by
      have h : postD 0 shock {t} = shock t := by
        funext i
        simp [postD]
      unfold cost
      rw [h, show shock t = (fun i => if i ∈ S t then 2 * (n : ℝ) - size t else 0) from rfl,
        flat_excess _ _ _ hb, hS t, show 2 * (n : ℝ) - size t - b = 2 * r - size t by
          dsimp [b]
          ring]
    have peak : cost {j} = r ^ 2 := by
      rw [single_cost, show size j = r from rfl, show 2 * r - r = r by ring,
        max_eq_right hr.le, sq]
    obtain ⟨G, hG, hmax⟩ := exists_max_image (insert ∅ P) cost
      ⟨∅, mem_insert_self _ _⟩
    have hL : 0 ≤ cost G := empty_cost.symm.le.trans (hmax ∅ (mem_insert_self _ _))
    have all := (hP.2 b (cost G)).mpr ⟨hL, fun F hF =>
      (isolated_iff shock F b (cost G)).mpr (hmax F (mem_insert_of_mem hF))⟩
    have hpeak : r ^ 2 ≤ cost G := peak.symm.le.trans
      ((isolated_iff shock {j} b (cost G)).mp (all {j} (by simp)))
    have hne : G ≠ ∅ := by
      intro h
      rw [h, empty_cost] at hpeak
      exact (sq_pos_of_ne_zero hr.ne').not_ge hpeak
    have hmem := (mem_insert.mp hG).resolve_left hne
    obtain ⟨t, rfl⟩ := card_eq_one.mp
      (le_antisymm (hP.1 G hmem) (card_pos.mpr (nonempty_iff_ne_empty.mpr hne)))
    by_cases ht : t = j
    · exact ht ▸ hmem
    · have hdiff : size t ≠ r := by
        intro he
        have he' : t.val + 1 = j.val + 1 := by
          change ((t.val + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) at he
          exact_mod_cast he
        exact ht (Fin.ext (Nat.add_right_cancel he'))
      rw [single_cost] at hpeak
      exact False.elim ((strict_peak hr hdiff).not_ge hpeak)
  have hsub : (univ.image (fun j : Fin n => ({j} : Finset (Fin n)))) ⊆ P := by
    intro F hF
    obtain ⟨j, _, rfl⟩ := mem_image.mp hF
    exact required j
  have hi : Function.Injective (fun j : Fin n => ({j} : Finset (Fin n))) := by
    intro i j h
    simpa using h
  simpa only [card_image_of_injective _ hi, card_univ, Fintype.card_fin] using
    card_le_card hsub

end EnergyLib.Grid.Contingencies.Sharp
