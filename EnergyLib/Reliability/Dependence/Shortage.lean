-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Dependence.Range
public import EnergyLib.Foundations.Reliability

/-!
# The worst expected shortage

Split demand into a share `t` for the first source and `D - t` for the second,
and size each alone. The sum of the two expected shortages bounds every joint
law. The best split is attained when low output from both sources coincides.
This is the comonotone extreme (Hoeffding, Fréchet) in dual form.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset EnergyLib.Foundations.Reliability

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Power short of demand `D` with outputs `x` and `y`, in the library's
reserve definition. -/
def shortage (D x y : ℝ) : ℝ := reserveRequirement D (x + y) 0

theorem shortage_eq (D x y : ℝ) : shortage D x y = max 0 (D - x - y) := by
  rw [shortage, reserveRequirement, add_zero, sub_add_eq_sub_sub]

def expectedShortage (P : ι → κ → ℝ) (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) : ℝ :=
  ∑ i, ∑ j, P i j * shortage D (w i) (s j)

/-- Expected shortages when each source alone serves its share of demand. -/
def splitShortage (a : ι → ℝ) (b : κ → ℝ) (w : ι → ℝ) (s : κ → ℝ) (D t : ℝ) : ℝ :=
  ∑ i, a i * max 0 (t - w i) + ∑ j, b j * max 0 (D - t - s j)

variable {a : ι → ℝ} {b : κ → ℝ} {P : ι → κ → ℝ}

theorem splitShortage_eq (hP : Joint a b P) (w : ι → ℝ) (s : κ → ℝ) (D t : ℝ) :
    splitShortage a b w s D t =
      ∑ i, ∑ j, P i j * (max 0 (t - w i) + max 0 (D - t - s j)) := by
  have h2 : ∑ j, b j * max 0 (D - t - s j) = ∑ i, ∑ j, P i j * max 0 (D - t - s j) := by
    rw [sum_comm]
    exact sum_congr rfl fun j _ => by rw [← sum_mul, hP.col]
  rw [splitShortage, h2, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← hP.row i, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- Every split bounds every joint law. -/
theorem expectedShortage_le_split (hP : Joint a b P) (w : ι → ℝ) (s : κ → ℝ) (D t : ℝ) :
    expectedShortage P w s D ≤ splitShortage a b w s D t := by
  rw [splitShortage_eq hP]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left ?_ (hP.nonneg i j)
  rw [shortage_eq]
  refine max_le (add_nonneg (le_max_left _ _) (le_max_left _ _)) ?_
  linarith [le_max_right 0 (t - w i), le_max_right 0 (D - t - s j)]

/-- The comonotone law pairs low with low. -/
theorem joint_min [LinearOrder ι] [LinearOrder κ] (ha : Masses a) (hb : Masses b) :
    Joint a b (cell min a b) :=
  joint_cell ha hb (fun _ h _ => min_eq_right h) (fun _ h _ => min_eq_left h)
    (fun _ _ h => min_eq_left h) (fun _ _ h => min_eq_right h) fun x x' y y' hx hy => by
      rcases le_total x y with h1 | h1 <;> rcases le_total x y' with h2 | h2 <;>
        rcases le_total x' y with h3 | h3 <;> rcases le_total x' y' with h4 | h4 <;>
          simp only [min_eq_left, min_eq_right, h1, h2, h3, h4] <;> linarith

/-- Cells carrying mass form a chain. -/
theorem cell_min_chain [LinearOrder ι] [LinearOrder κ] (ha : Masses a) (hb : Masses b)
    {i i' : ι} {j j' : κ} (h : cell min a b i j ≠ 0) (h' : cell min a b i' j' ≠ 0) (hi : i < i') :
    j ≤ j' := by
  by_contra! hj
  have e1 := before_add_le ha.nonneg hi
  have e2 := before_add_le hb.nonneg hj
  have a1 := ha.nonneg i
  have a2 := ha.nonneg i'
  have b1 := hb.nonneg j
  have b2 := hb.nonneg j'
  have k1 : before b j < before a i + a i := by
    by_contra! hc
    refine h ?_
    rw [cell, min_eq_left (by linarith), min_eq_left (by linarith), min_eq_left hc,
      min_eq_left (by linarith)]
    ring
  have k2 : before a i' < before b j' + b j' := by
    by_contra! hc
    refine h' ?_
    rw [cell, min_eq_right (by linarith), min_eq_right hc, min_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring
  linarith

/-- **Exact worst expected shortage.** Some split of demand equals the
expected shortage of some joint law, so it is the largest over all joint laws
and the least over all splits. -/
theorem shortage_duality (ha : Masses a) (hb : Masses b) (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) :
    ∃ P t, Joint a b P ∧ expectedShortage P w s D = splitShortage a b w s D t ∧
      (∀ Q, Joint a b Q → expectedShortage Q w s D ≤ expectedShortage P w s D) ∧
      ∀ u, splitShortage a b w s D t ≤ splitShortage a b w s D u := by
  let _ : LinearOrder ι := outputOrder w
  let _ : LinearOrder κ := outputOrder s
  have hP := joint_min ha hb
  set P := cell min a b with hPdef
  let S : Finset (ι × κ) := univ.filter fun p => P p.1 p.2 ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    have h0 : ∀ i j, P i j = 0 := fun i j => by
      by_contra hn
      exact h ⟨(i, j), by simpa [S] using hn⟩
    have := hP.total ha
    simp [h0] at this
  let f : ι × κ → ℝ := fun p => min (w p.1) (D - s p.2)
  obtain ⟨p, hp, hmax⟩ := exists_max_image S f hS
  have key : ∀ i j, P i j ≠ 0 → f (i, j) ≤ f p ∧ f p ≤ max (w i) (D - s j) := by
    intro i j h
    refine ⟨hmax (i, j) (by simpa [S] using h), ?_⟩
    have hp' : P p.1 p.2 ≠ 0 := by simpa [S] using hp
    rcases lt_trichotomy i p.1 with hi | hi | hi
    · have := outputOrder_le (cell_min_chain ha hb h hp' hi)
      exact (min_le_right _ _).trans (le_trans (by linarith) (le_max_right _ _))
    · exact (min_le_left _ _).trans (le_trans (by rw [hi]) (le_max_left _ _))
    · exact (min_le_left _ _).trans (le_trans (outputOrder_le (w := w) hi.le) (le_max_left _ _))
  have eq : expectedShortage P w s D = splitShortage a b w s D (f p) := by
    rw [splitShortage_eq hP]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : P i j = 0
    · rw [h, zero_mul, zero_mul]
    · obtain ⟨h1, h2⟩ := key i j h
      change min (w i) (D - s j) ≤ f p at h1
      rw [shortage_eq]
      congr 1
      rcases le_total (w i) (D - s j) with hc | hc
      · rw [min_eq_left hc] at h1
        rw [max_eq_right hc] at h2
        rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
        ring
      · rw [min_eq_right hc] at h1
        rw [max_eq_left hc] at h2
        rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
  exact ⟨P, f p, hP, eq, fun Q hQ => eq ▸ expectedShortage_le_split hQ w s D _,
    fun u => eq ▸ expectedShortage_le_split hP w s D u⟩

end EnergyLib.Reliability.Dependence
