-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# How two investments can cover a finite family of requirements

Row i needs r i units and gains a i, b i per unit spent on the two projects.
Both returns are nonnegative. A single row gives a budget floor. When two
rows prefer different projects, a weighted sum eliminates the split between
projects and can give a strictly higher floor. These bounds suffice, including
for ties, negative needs and zero returns. No optimization oracle is used.
-/

@[expose] public noncomputable section
namespace EnergyLib.TwoProjects

open Finset

variable {I : Type*}

/-- Maximum with a zero fallback, also for an empty index type. -/
def peak [Fintype I] (f : I → ℝ) : ℝ :=
  (insert 0 (univ.image f)).max' (by simp)

theorem peak_le_iff [Fintype I] (f : I → ℝ) (z : ℝ) :
    peak f ≤ z ↔ 0 ≤ z ∧ ∀ i, f i ≤ z := by
  simp [peak, Finset.max'_le_iff]

theorem peak_attained [Fintype I] (f : I → ℝ) (h : 0 < peak f) :
    ∃ i, f i = peak f := by
  have hm : peak f ∈ insert 0 (univ.image f) := max'_mem _ _
  simpa [h.ne'] using hm

variable (r a b : I → ℝ)

/-- No investment can cover a positive requirement on a zero-return row. -/
def Reachable : Prop := ∀ i, a i = 0 → b i = 0 → r i ≤ 0

/-- Cheapest cost for row i alone. The zero denominator is handled by Reachable. -/
def single (i : I) : ℝ := r i / max (a i) (b i)

/-- Cost implied by two rows that favor opposite investments. -/
def joint (ij : I × I) : ℝ :=
  let i := ij.1
  let j := ij.2
  if b i < a i ∧ a j < b j then
    ((b j - a j) * r i + (a i - b i) * r j) / (a i * b j - b i * a j)
  else 0

/-- Both budget floors and a zero option. -/
def minimum [Fintype I] : ℝ :=
  max (peak (single r a b)) (peak (joint r a b))

/-- Least spend on the first project forced by row i at total cost z. -/
def lower (z : ℝ) (i : I) : ℝ :=
  if b i < a i then (r i - b i * z) / (a i - b i) else 0

/-- A split of z that satisfies every row. -/
def Covers (x y : ℝ) : Prop :=
  0 ≤ x ∧ 0 ≤ y ∧ ∀ i, r i ≤ a i * x + b i * y

variable {r a b} {i j : I} {x y z : ℝ}

theorem det_pos (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : b i < a i) (hj : a j < b j) : 0 < a i * b j - b i * a j := by
  exact sub_pos.mpr (mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hi.le hj (ha j)
    ((hb i).trans_lt hi))

/-- Multiplying the two inequalities by opposite return differences cancels
the choice of split. -/
theorem joint_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi' : r i ≤ a i * x + b i * y) (hj' : r j ≤ a j * x + b j * y) :
    joint r a b (i, j) ≤ x + y := by
  simp only [joint]
  split
  · next hs =>
      apply (div_le_iff₀ (det_pos ha hb hs.1 hs.2)).mpr
      have hi := mul_le_mul_of_nonneg_left hi' (sub_nonneg.mpr hs.2.le)
      have hj := mul_le_mul_of_nonneg_left hj' (sub_nonneg.mpr hs.1.le)
      linarith only [hi, hj]
  · exact add_nonneg hx hy

theorem single_le (ha : 0 ≤ a) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : r i ≤ a i * x + b i * y) :
    single r a b i ≤ x + y := by
  have hz := add_nonneg hx hy
  unfold single
  rcases (le_max_of_le_left (show 0 ≤ a i from ha i) : 0 ≤ max (a i) (b i)).eq_or_lt with he | hp
  · simpa [← he] using hz
  apply (div_le_iff₀ hp).mpr
  rw [mul_comm, mul_add]
  exact hi.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hx)
    (mul_le_mul_of_nonneg_right (le_max_right _ _) hy))

variable [Fintype I]

theorem necessary (ha : 0 ≤ a) (hb : 0 ≤ b) (h : Covers r a b x y) :
    Reachable r a b ∧ minimum r a b ≤ x + y := by
  have hz := add_nonneg h.1 h.2.1
  refine ⟨fun i h₁ h₂ => ?_, max_le ((peak_le_iff _ _).mpr ⟨hz, fun i =>
    single_le ha h.1 h.2.1 (h.2.2 i)⟩)
    ((peak_le_iff _ _).mpr ⟨hz, fun ij =>
      joint_le ha hb h.1 h.2.1 (h.2.2 ij.1) (h.2.2 ij.2)⟩)⟩
  simpa [h₁, h₂] using h.2.2 i

omit [Fintype I] in
/-- If the single-row test passes, the higher return times the total budget
covers that row. This also accounts for zero returns, without dividing by zero. -/
theorem row_le (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : Reachable r a b)
    (hs : single r a b i ≤ z) : r i ≤ max (a i) (b i) * z := by
  rcases (le_max_of_le_left (show 0 ≤ a i from ha i) : 0 ≤ max (a i) (b i)).eq_or_lt with he | hp
  · have h := max_le_iff.mp he.ge
    rw [← he, zero_mul]
    exact hr i (le_antisymm h.1 (ha i)) (le_antisymm h.2 (hb i))
  · rw [mul_comm]
    exact (div_le_iff₀ hp).mp hs

omit [Fintype I] in
/-- The joint floor is exactly the condition that i's lower bound on the
first spend fits under j's upper bound. -/
theorem compatible (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hi : b i < a i) (hj : a j < b j) (h : joint r a b (i, j) ≤ z) :
    lower r a b z i ≤ (b j * z - r j) / (b j - a j) := by
  simp only [joint, ite_eq_left (And.intro hi hj)] at h
  have hp := (div_le_iff₀ (det_pos ha hb hi hj)).mp h
  rw [lower, ite_eq_left hi, div_le_div_iff₀ (sub_pos.mpr hi) (sub_pos.mpr hj)]
  linarith only [hp]

/-- Construct the leftmost feasible split at any budget passing the tests. -/
theorem allocate (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : Reachable r a b)
    (hz : minimum r a b ≤ z) :
    Covers r a b (peak (lower r a b z)) (z - peak (lower r a b z)) := by
  obtain ⟨hs, hp⟩ := max_le_iff.mp hz
  obtain ⟨hz0, hs'⟩ := (peak_le_iff _ _).mp hs
  have hp' := ((peak_le_iff _ _).mp hp).2
  have hrow (i : I) := row_le ha hb hr (hs' i)
  let u := lower r a b z
  have hx := (peak_le_iff u (peak u)).mp le_rfl
  have hu : peak u ≤ z := by
    refine (peak_le_iff u z).mpr ⟨hz0, fun i => ?_⟩
    by_cases hi : b i < a i
    · rw [show u = lower r a b z from rfl, lower, ite_eq_left hi, div_le_iff₀ (sub_pos.mpr hi)]
      have h := hrow i
      rw [max_eq_left hi.le] at h
      linarith only [h]
    · simpa [u, lower, hi] using hz0
  refine ⟨hx.1, sub_nonneg.mpr hu, fun j => ?_⟩
  change r j ≤ a j * peak u + b j * (z - peak u)
  have h := hrow j
  rcases lt_trichotomy (b j) (a j) with hj | hj | hj
  · have hh : lower r a b z j ≤ peak u := hx.2 j
    rw [lower, ite_eq_left hj, div_le_iff₀ (sub_pos.mpr hj)] at hh
    linarith only [hh]
  · rw [hj, max_self] at h
    rw [hj]
    linarith only [h]
  · rw [max_eq_right hj.le] at h
    have hh : 0 ≤ (b j * z - r j) / (b j - a j) :=
      div_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hj.le)
    have hxj : peak u ≤ (b j * z - r j) / (b j - a j) := by
      refine (peak_le_iff _ _).mpr ⟨hh, fun i => ?_⟩
      by_cases hi : b i < a i
      · exact compatible ha hb hi hj (hp' (i, j))
      · simpa [u, lower, hi] using hh
    rw [le_div_iff₀ (sub_pos.mpr hj)] at hxj
    linarith only [hxj]

/-- Exact minimum, with equality attainable and slack budgets allowed. -/
theorem budget_iff (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∃ x y, Covers r a b x y ∧ x + y ≤ z) ↔
      Reachable r a b ∧ minimum r a b ≤ z := by
  constructor
  · rintro ⟨x, y, h, hz⟩
    exact ⟨(necessary ha hb h).1, (necessary ha hb h).2.trans hz⟩
  · rintro ⟨hr, hz⟩
    exact ⟨_, _, allocate ha hb hr hz, (add_sub_cancel _ _).le⟩

/-- One row or two rows certify every positive price floor. -/
theorem witness (h : 0 < minimum r a b) :
    (∃ i, single r a b i = minimum r a b) ∨
      ∃ i j, b i < a i ∧ a j < b j ∧ joint r a b (i, j) = minimum r a b := by
  rcases le_total (peak (joint r a b)) (peak (single r a b)) with hs | hs
  · have he : minimum r a b = peak (single r a b) := max_eq_left hs
    rw [he] at h ⊢
    exact Or.inl (peak_attained _ h)
  · have he : minimum r a b = peak (joint r a b) := max_eq_right hs
    rw [he] at h ⊢
    obtain ⟨⟨i,j⟩, hij⟩ := peak_attained _ h
    refine Or.inr ⟨i, j, ?_⟩
    by_cases hp : b i < a i ∧ a j < b j
    · exact ⟨hp.1, hp.2, hij⟩
    · have h0 : joint r a b (i, j) = 0 := by simp [joint, hp]
      exact (h.ne (h0.symm.trans hij)).elim

/-- For a positive optimum, the same two rows rule out *all* cheaper splits.
When one row suffices it may be repeated. -/
theorem two_rows (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < minimum r a b) :
    ∃ i j, ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      r i ≤ a i * x + b i * y → r j ≤ a j * x + b j * y →
      minimum r a b ≤ x + y := by
  rcases witness h with ⟨i, hi⟩ | ⟨i, j, _, _, hij⟩
  · exact ⟨i, i, fun _ _ hx hy h₁ _ => hi.ge.trans (single_le ha hx hy h₁)⟩
  · exact ⟨i, j, fun _ _ hx hy h₁ h₂ => hij.ge.trans (joint_le ha hb hx hy h₁ h₂)⟩

/-- Two nonnegative cut prices value either project's returns at most at
par. Their combined value on the requirements certifies the budget z. -/
def Priced (r a b : I → ℝ) (i j : I) (u v z : ℝ) : Prop :=
  0 ≤ u ∧ 0 ≤ v ∧ u * a i + v * a j ≤ 1 ∧ u * b i + v * b j ≤ 1 ∧
    z = u * r i + v * r j

omit [Fintype I] in
/-- Verifying the lower bound needs only the two selected requirements. -/
theorem priced_le {u v : ℝ} (h : Priced r a b i j u v z) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hi : r i ≤ a i * x + b i * y) (hj : r j ≤ a j * x + b j * y) : z ≤ x + y := by
  obtain ⟨hu, hv, ha, hb, he⟩ := h
  rw [he]
  calc
    _ ≤ u * (a i * x + b i * y) + v * (a j * x + b j * y) :=
      add_le_add (mul_le_mul_of_nonneg_left hi hu) (mul_le_mul_of_nonneg_left hj hv)
    _ = (u * a i + v * a j) * x + (u * b i + v * b j) * y := by ring
    _ ≤ x + y := add_le_add (mul_le_of_le_one_left hx ha) (mul_le_of_le_one_left hy hb)

/-- Every positive price floor has a sparse dual witness with explicit
weights. A single binding row uses weight zero on the second copy. -/
theorem prices_exist (ha : 0 ≤ a) (hb : 0 ≤ b) (h : 0 < minimum r a b) :
    ∃ i j u v, Priced r a b i j u v (minimum r a b) := by
  rcases witness h with ⟨i, hi⟩ | ⟨i, j, hi, hj, hij⟩
  · let m := max (a i) (b i)
    have hm : 0 < m := by
      have h0 : 0 ≤ m := le_max_of_le_left (ha i)
      refine h0.lt_of_ne fun he => h.ne ?_
      rw [← hi, single, show max (a i) (b i) = 0 from he.symm, div_zero]
    refine ⟨i, i, 1 / m, 0, div_nonneg zero_le_one hm.le, le_rfl, ?_, ?_, ?_⟩
    · rw [zero_mul, add_zero, div_mul_eq_mul_div, one_mul, div_le_iff₀ hm, one_mul]
      exact le_max_left _ _
    · rw [zero_mul, add_zero, div_mul_eq_mul_div, one_mul, div_le_iff₀ hm, one_mul]
      exact le_max_right _ _
    · rw [zero_mul, add_zero, div_mul_eq_mul_div, one_mul]
      exact hi.symm
  · let D := a i * b j - b i * a j
    have hd : 0 < D := det_pos ha hb hi hj
    refine ⟨i, j, (b j - a j) / D, (a i - b i) / D,
      div_nonneg (sub_nonneg.mpr hj.le) hd.le, div_nonneg (sub_nonneg.mpr hi.le) hd.le,
      ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd, one_mul]
      unfold D
      exact le_of_eq (by ring)
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_le_iff₀ hd, one_mul]
      unfold D
      exact le_of_eq (by ring)
    · rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
      simp only [joint, ite_eq_left (And.intro hi hj)] at hij
      exact hij.symm

end EnergyLib.TwoProjects
