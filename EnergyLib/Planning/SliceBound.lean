-- SPDX-License-Identifier: 0BSD
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lower bounds on shared capacity from the positions of the sites

Sites `v` sit on a network whose edge `e` joins `src e` and `dst e` and is built with capacity
`c e`. Object `i` has size `b i` and has to be shared across the sites in `S i`: a reserve that
several regions draw on, a data set that several control rooms keep in step. A cut `A` of the sites
is *feasible* when the capacity crossing it is at least the total size of the objects with sites on
both sides. These cut conditions are what a fractional routing of every object has to meet.

Give each site a position `x v` in a real inner product space and take a direction `u`. The
*width* of a set of sites in the direction `u` is the spread of `⟪u, x v⟫` over the set.

* `sum_mul_width_le`: if only the cuts by hyperplanes perpendicular to `u` are feasible, then
  `∑ i, b i * width (S i) ≤ ∑ e, c e * |⟪u, x (src e) - x (dst e)⟫|`. No sign conditions are needed.
  The proof slices the line at every value that occurs and adds the cut conditions, weighted by the
  gaps between consecutive values; it is a finite sum, with no integrals.
* `sum_mul_dirWidth_le`: the same statement for positions in an inner product space.
* `sum_mul_weighted_le`: for directions `u j` and weights `lam j ≥ 0` with
  `∑ j, lam j * |⟪u j, x (src e) - x (dst e)⟫| ≤ w e` on every edge, the cost `∑ e, w e * c e` of a
  feasible network is at least `∑ i, b i * ∑ j, lam j * width_{u j} (S i)`.
* `sum_mul_rectilinear_le`: two coordinate directions with unit weights, which is the half-perimeter
  bound used for wire length in chip layout.
* `exists_dual_of_direction`: the slices perpendicular to `u`, each priced at the gap after it, are
  a feasible solution of the dual of the cut-covering linear program with value
  `∑ i, b i * width (S i)`. `dual_value_le` is weak duality for any finite family of cuts.
* `triangle_sum_eq_width`: three sites joined in a triangle, capacity `1 / 2` on each edge and one
  object of size `1` on all three: the network is feasible and the bound is an equality in every
  direction, so it cannot be improved.
* `width_singleton`, `sum_mul_width_empty`, `abs_sub_le_width`: an object at one site needs no
  capacity, no objects need none, and every edge between two sites of a set is at most its width.

Averaging over directions in the plane turns widths into half the perimeter of the convex hull and
`|⟪u, d⟫|` into the length of `d` (the formula of Cauchy and Crofton), so these bounds are the
finite, one-direction-at-a-time form of "a shared object costs at least half the perimeter of its
sites". For one object and unit capacities this is the classical lower bound for Steiner trees;
the two-direction form is the half-perimeter wire length estimate. The slicing mechanism is the
one used for weighted wire length by the Arithmetic Tensor Geometry preprints (OpenAI, December
2026), where the half perimeter times the log of a dimension is a spectral invariant; none of
their tensor claims is used or checked here. Nothing here is about power flow physics: the network
is a capacity model only.
-/

@[expose] public section

open scoped BigOperators
open Finset

namespace EnergyLib.SliceBound

noncomputable section

variable {V E I : Type*}

/-- The edge `e` crosses `A` when exactly one of its ends is in `A`. -/
def Crosses (src dst : E → V) (A : Set V) (e : E) : Prop :=
  (src e ∈ A ↔ dst e ∉ A)

/-- An object shared by the sites in `S` has to cross `A` when `S` has sites on both sides. -/
def Splits (S : Finset V) (A : Set V) : Prop :=
  (∃ v ∈ S, v ∈ A) ∧ ∃ v ∈ S, v ∉ A

open Classical in
/-- The capacity that crosses `A`. -/
def cutCapacity [Fintype E] (src dst : E → V) (c : E → ℝ) (A : Set V) : ℝ :=
  ∑ e, if Crosses src dst A e then c e else 0

open Classical in
/-- The total size of the objects that have to cross `A`. -/
def cutDemand [Fintype I] (S : I → Finset V) (b : I → ℝ) (A : Set V) : ℝ :=
  ∑ i, if Splits (S i) A then b i else 0

/-- Every cut carries at least its demand. -/
def CutFeasible [Fintype E] [Fintype I] (src dst : E → V) (c : E → ℝ) (S : I → Finset V)
    (b : I → ℝ) : Prop :=
  ∀ A : Set V, cutDemand S b A ≤ cutCapacity src dst c A

/-- The spread of the values `t v` over `S`, and `0` for the empty set. -/
def width (S : Finset V) (t : V → ℝ) : ℝ :=
  if h : S.Nonempty then S.sup' h t - S.inf' h t else 0

/-! ### Slicing a line at finitely many values -/

/-- The distance from `τ` to the next larger element of `T`, and `0` if there is none. -/
def gap (T : Finset ℝ) (τ : ℝ) : ℝ :=
  if h : (T.filter (τ < ·)).Nonempty then (T.filter (τ < ·)).min' h - τ else 0

theorem gap_nonneg (T : Finset ℝ) (τ : ℝ) : 0 ≤ gap T τ := by
  rw [gap]
  split_ifs with h
  · have := (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
    linarith
  · exact le_rfl

/-- Between two elements of `T` the gaps add up to the distance. -/
theorem sum_gap (T : Finset ℝ) {x y : ℝ} (hx : x ∈ T) (hy : y ∈ T) (hxy : x ≤ y) :
    ∑ τ ∈ T.filter (fun τ => x ≤ τ ∧ τ < y), gap T τ = y - x := by
  suffices key : ∀ n, ∀ y ∈ T, (T.filter (· < y)).card = n → x ≤ y →
      ∑ τ ∈ T.filter (fun τ => x ≤ τ ∧ τ < y), gap T τ = y - x from key _ y hy rfl hxy
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro y hy hn hxy
  rcases hxy.eq_or_lt with h | hlt
  · have h0 : T.filter (fun τ => x ≤ τ ∧ τ < y) = ∅ :=
      Finset.filter_false_of_mem fun τ _ hτ => by linarith [hτ.1, hτ.2]
    rw [h0, Finset.sum_empty, h, sub_self]
  · have hxL : x ∈ T.filter (· < y) := Finset.mem_filter.2 ⟨hx, hlt⟩
    obtain ⟨z, hzL, hzmax⟩ : ∃ z ∈ T.filter (· < y), ∀ w ∈ T.filter (· < y), w ≤ z :=
      ⟨_, Finset.max'_mem _ ⟨x, hxL⟩, fun w hw => Finset.le_max' _ w hw⟩
    have hzT : z ∈ T := (Finset.mem_filter.1 hzL).1
    have hzy : z < y := (Finset.mem_filter.1 hzL).2
    have hxz : x ≤ z := hzmax x hxL
    have hle : ∀ w ∈ T, w < y → w ≤ z := fun w hw hwy => hzmax w (Finset.mem_filter.2 ⟨hw, hwy⟩)
    have hne : (T.filter (z < ·)).Nonempty := ⟨y, Finset.mem_filter.2 ⟨hy, hzy⟩⟩
    have hmin : (T.filter (z < ·)).min' hne = y := by
      apply le_antisymm (Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hy, hzy⟩))
      apply Finset.le_min'
      intro w hw
      obtain ⟨hwT, hzw⟩ := Finset.mem_filter.1 hw
      by_contra hwy
      exact absurd (hle w hwT (lt_of_not_ge hwy)) (not_le.2 hzw)
    have hgap : gap T z = y - z := by rw [gap, dif_pos hne, hmin]
    have hsplit : T.filter (fun τ => x ≤ τ ∧ τ < y) =
        insert z (T.filter (fun τ => x ≤ τ ∧ τ < z)) := by
      ext τ
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hτ, hxτ, hτy⟩
        rcases (hle τ hτ hτy).eq_or_lt with h | h
        · exact Or.inl h
        · exact Or.inr ⟨hτ, hxτ, h⟩
      · rintro (h | ⟨hτ, hxτ, hτz⟩)
        · subst h
          exact ⟨hzT, hxz, hzy⟩
        · exact ⟨hτ, hxτ, hτz.trans hzy⟩
    have hnot : z ∉ T.filter (fun τ => x ≤ τ ∧ τ < z) := by simp
    have hcard : (T.filter (· < z)).card < n := by
      rw [← hn]
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).2 ⟨z, Finset.mem_filter.2 ⟨hzT, hzy⟩, by simp⟩
      intro w hw
      simp only [Finset.mem_filter] at hw ⊢
      exact ⟨hw.1, hw.2.trans hzy⟩
    rw [hsplit, Finset.sum_insert hnot, hgap, ih _ hcard z hzT rfl hxz]
    ring

theorem max_sub_min_eq_abs_sub (a b : ℝ) : max a b - min a b = |a - b| := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, min_eq_left h, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h)]
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (sub_nonneg.2 h)]

theorem crosses_iff (src dst : E → V) (t : V → ℝ) (τ : ℝ) (e : E) :
    Crosses src dst {v | t v ≤ τ} e ↔
      min (t (src e)) (t (dst e)) ≤ τ ∧ τ < max (t (src e)) (t (dst e)) := by
  simp only [Crosses, Set.mem_setOf_eq, min_le_iff, lt_max_iff, ← not_le]
  tauto

theorem splits_iff {S : Finset V} (hS : S.Nonempty) (t : V → ℝ) (τ : ℝ) :
    Splits S {v | t v ≤ τ} ↔ S.inf' hS t ≤ τ ∧ τ < S.sup' hS t := by
  simp only [Splits, Set.mem_setOf_eq, Finset.inf'_le_iff, Finset.lt_sup'_iff, not_le]

open Classical in
/-- The slices that an edge crosses, priced at their gaps, add up to the length of its
projection. -/
theorem sum_gap_crosses (src dst : E → V) (t : V → ℝ) {T : Finset ℝ} (e : E)
    (hs : t (src e) ∈ T) (hd : t (dst e) ∈ T) :
    ∑ τ ∈ T, (if Crosses src dst {v | t v ≤ τ} e then gap T τ else 0) =
      |t (src e) - t (dst e)| := by
  have hmin : min (t (src e)) (t (dst e)) ∈ T := by
    rcases min_choice (t (src e)) (t (dst e)) with h | h <;> rw [h] <;> assumption
  have hmax : max (t (src e)) (t (dst e)) ∈ T := by
    rcases max_choice (t (src e)) (t (dst e)) with h | h <;> rw [h] <;> assumption
  rw [← Finset.sum_filter, Finset.filter_congr (fun τ _ => crosses_iff src dst t τ e),
    sum_gap T hmin hmax min_le_max, max_sub_min_eq_abs_sub]

open Classical in
/-- The slices that split a set, priced at their gaps, add up to its width. -/
theorem sum_gap_splits (S : Finset V) (t : V → ℝ) {T : Finset ℝ} (hT : ∀ v ∈ S, t v ∈ T) :
    ∑ τ ∈ T, (if Splits S {v | t v ≤ τ} then gap T τ else 0) = width S t := by
  by_cases hne : S.Nonempty
  · obtain ⟨j, hj, hjeq⟩ := Finset.exists_mem_eq_inf' hne t
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' hne t
    have hinf : S.inf' hne t ∈ T := by rw [hjeq]; exact hT j hj
    have hsup : S.sup' hne t ∈ T := by rw [hkeq]; exact hT k hk
    have hle : S.inf' hne t ≤ S.sup' hne t := (Finset.inf'_le t hj).trans (Finset.le_sup' t hj)
    rw [width, dif_pos hne, ← Finset.sum_filter,
      Finset.filter_congr (fun τ _ => splits_iff hne t τ), sum_gap T hinf hsup hle]
  · rw [width, dif_neg hne]
    apply Finset.sum_eq_zero
    intro τ _
    rw [if_neg]
    rintro ⟨⟨v, hv, _⟩, _⟩
    exact hne ⟨v, hv⟩

/-! ### The bound in one direction -/

variable [Fintype E] [Fintype I]

/-- **Slice bound.** If every cut by a threshold of `t` is feasible, the capacity weighted by
the projected edge lengths is at least the sizes weighted by the widths. -/
theorem sum_mul_width_le (src dst : E → V) (c : E → ℝ) (S : I → Finset V) (b : I → ℝ)
    (t : V → ℝ)
    (h : ∀ τ : ℝ, cutDemand S b {v | t v ≤ τ} ≤ cutCapacity src dst c {v | t v ≤ τ}) :
    ∑ i, b i * width (S i) t ≤ ∑ e, c e * |t (src e) - t (dst e)| := by
  classical
  obtain ⟨T, hsrc, hdst, hS⟩ : ∃ T : Finset ℝ, (∀ e, t (src e) ∈ T) ∧ (∀ e, t (dst e) ∈ T) ∧
      ∀ i, ∀ v ∈ S i, t v ∈ T :=
    ⟨(univ.image fun e => t (src e)) ∪ (univ.image fun e => t (dst e)) ∪
        univ.biUnion fun i => (S i).image t,
      fun e => Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun e => t (src e)) (Finset.mem_univ e))),
      fun e => Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun e => t (dst e)) (Finset.mem_univ e))),
      fun i v hv => Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, Finset.mem_image_of_mem t hv⟩)⟩
  calc ∑ i, b i * width (S i) t
      = ∑ τ ∈ T, gap T τ * cutDemand S b {v | t v ≤ τ} := by
        simp only [← sum_gap_splits (S _) t (hS _), cutDemand, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ τ ∈ T, gap T τ * cutCapacity src dst c {v | t v ≤ τ} :=
        Finset.sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (h τ) (gap_nonneg T τ)
    _ = ∑ e, c e * |t (src e) - t (dst e)| := by
        simp only [← sum_gap_crosses src dst t _ (hsrc _) (hdst _), cutCapacity, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun τ _ => ?_
        split_ifs <;> ring

variable {src dst : E → V} {c : E → ℝ} {S : I → Finset V} {b : I → ℝ}

/-- The slice bound for positions in a real inner product space and a direction `u`. -/
theorem sum_mul_dirWidth_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x : V → F) (u : F) (h : CutFeasible src dst c S b) :
    ∑ i, b i * width (S i) (fun v => inner ℝ u (x v)) ≤
      ∑ e, c e * |inner ℝ u (x (src e) - x (dst e))| := by
  have key := sum_mul_width_le src dst c S b (fun v => inner ℝ u (x v)) (fun τ => h _)
  simpa only [inner_sub_right] using key

/-- **Weighted slice certificate.** Directions `u j` with weights `lam j ≥ 0` that never charge an
edge more than its cost `w e` give a lower bound on the cost of every feasible network. -/
theorem sum_mul_weighted_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {J : Type*} [Fintype J] (x : V → F) (u : J → F) (lam : J → ℝ) (w : E → ℝ)
    (hlam : ∀ j, 0 ≤ lam j) (hc : ∀ e, 0 ≤ c e)
    (hw : ∀ e, ∑ j, lam j * |inner ℝ (u j) (x (src e) - x (dst e))| ≤ w e)
    (h : CutFeasible src dst c S b) :
    ∑ i, b i * ∑ j, lam j * width (S i) (fun v => inner ℝ (u j) (x v)) ≤ ∑ e, w e * c e := by
  calc ∑ i, b i * ∑ j, lam j * width (S i) (fun v => inner ℝ (u j) (x v))
      = ∑ j, lam j * ∑ i, b i * width (S i) (fun v => inner ℝ (u j) (x v)) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ j, lam j * ∑ e, c e * |inner ℝ (u j) (x (src e) - x (dst e))| :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (sum_mul_dirWidth_le x (u j) h) (hlam j)
    _ = ∑ e, c e * ∑ j, lam j * |inner ℝ (u j) (x (src e) - x (dst e))| := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ e, w e * c e :=
        Finset.sum_le_sum fun e _ => by
          rw [mul_comm (w e)]
          exact mul_le_mul_of_nonneg_left (hw e) (hc e)

/-- **Half-perimeter bound.** With two coordinates and rectilinear edge lengths. -/
theorem sum_mul_rectilinear_le (px py : V → ℝ) (h : CutFeasible src dst c S b) :
    ∑ i, b i * (width (S i) px + width (S i) py) ≤
      ∑ e, c e * (|px (src e) - px (dst e)| + |py (src e) - py (dst e)|) := by
  have h1 := sum_mul_width_le src dst c S b px (fun τ => h _)
  have h2 := sum_mul_width_le src dst c S b py (fun τ => h _)
  simp only [mul_add, Finset.sum_add_distrib]
  linarith

/-! ### The cut-covering linear program -/

open Classical in
/-- **Weak duality.** Prices `y k ≥ 0` on any finite family of cuts that never charge an edge more
than its cost bound the cost of every feasible network. -/
theorem dual_value_le {K : Type*} [Fintype K] (A : K → Set V) (y : K → ℝ) (w : E → ℝ)
    (hy : ∀ k, 0 ≤ y k) (hc : ∀ e, 0 ≤ c e)
    (hdual : ∀ e, ∑ k, (if Crosses src dst (A k) e then y k else 0) ≤ w e)
    (h : ∀ k, cutDemand S b (A k) ≤ cutCapacity src dst c (A k)) :
    ∑ k, y k * cutDemand S b (A k) ≤ ∑ e, w e * c e := by
  calc ∑ k, y k * cutDemand S b (A k)
      ≤ ∑ k, y k * cutCapacity src dst c (A k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hy k)
    _ = ∑ e, c e * ∑ k, (if Crosses src dst (A k) e then y k else 0) := by
        simp only [cutCapacity, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> ring
    _ ≤ ∑ e, w e * c e :=
        Finset.sum_le_sum fun e _ => by
          rw [mul_comm (w e)]
          exact mul_le_mul_of_nonneg_left (hdual e) (hc e)

open Classical in
/-- **Slices are a dual solution.** The threshold cuts of `t` at finitely many values, priced at
the gaps after them, charge each edge exactly its projected length and are worth the sizes times
the widths. -/
theorem exists_dual_of_direction (src dst : E → V) (S : I → Finset V) (b : I → ℝ) (t : V → ℝ) :
    ∃ T : Finset ℝ, (∀ τ ∈ T, 0 ≤ gap T τ) ∧
      (∀ e, ∑ τ ∈ T, (if Crosses src dst {v | t v ≤ τ} e then gap T τ else 0) =
        |t (src e) - t (dst e)|) ∧
      ∑ τ ∈ T, gap T τ * cutDemand S b {v | t v ≤ τ} = ∑ i, b i * width (S i) t := by
  refine ⟨(univ.image fun e => t (src e)) ∪ (univ.image fun e => t (dst e)) ∪
        univ.biUnion fun i => (S i).image t, fun τ _ => gap_nonneg _ τ, fun e => ?_, ?_⟩
  · exact sum_gap_crosses src dst t e
      (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem (fun e => t (src e)) (Finset.mem_univ e))))
      (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun e => t (dst e)) (Finset.mem_univ e))))
  · simp only [← sum_gap_splits (S _) t (fun v hv => Finset.mem_union_right _
        (Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, Finset.mem_image_of_mem t hv⟩)),
      cutDemand, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun τ _ => ?_
    split_ifs <;> ring

/-! ### Degenerate cases and a sharp example -/

theorem width_singleton (v : V) (t : V → ℝ) : width {v} t = 0 := by
  simp [width]

theorem width_nonneg (S : Finset V) (t : V → ℝ) : 0 ≤ width S t := by
  rw [width]
  split_ifs with h
  · obtain ⟨v, hv⟩ := h
    linarith [Finset.inf'_le t hv, Finset.le_sup' t hv]
  · exact le_rfl

theorem abs_sub_le_width {S : Finset V} {v w : V} (hv : v ∈ S) (hw : w ∈ S) (t : V → ℝ) :
    |t v - t w| ≤ width S t := by
  rw [width, dif_pos ⟨v, hv⟩]
  have h1 := Finset.inf'_le t hv
  have h2 := Finset.le_sup' t hv
  have h3 := Finset.inf'_le t hw
  have h4 := Finset.le_sup' t hw
  rw [abs_sub_le_iff]
  constructor <;> linarith

/-- With no objects there is nothing to bound. -/
theorem sum_mul_width_empty [IsEmpty I] (S : I → Finset V) (b : I → ℝ) (t : V → ℝ) :
    ∑ i, b i * width (S i) t = 0 := by
  simp

theorem three_abs_le {a b c W : ℝ} (h1 : |a - b| ≤ W) (h2 : |b - c| ≤ W) (h3 : |c - a| ≤ W) :
    |a - b| + |b - c| + |c - a| ≤ 2 * W := by
  rcases abs_cases (a - b) with ⟨e1, s1⟩ | ⟨e1, s1⟩ <;>
    rcases abs_cases (b - c) with ⟨e2, s2⟩ | ⟨e2, s2⟩ <;>
    rcases abs_cases (c - a) with ⟨e3, s3⟩ | ⟨e3, s3⟩ <;> linarith

/-- The triangle on three sites, edge `e` joining `e` and `e + 1`, with capacity `1 / 2` each,
carries one object of size `1` shared by all three sites. -/
theorem triangle_feasible :
    CutFeasible (fun e : Fin 3 => e) (fun e => e + 1) (fun _ => 1 / 2)
      (fun _ : Fin 1 => (univ : Finset (Fin 3))) (fun _ => 1) := by
  intro A
  by_cases h0 : (0 : Fin 3) ∈ A <;> by_cases h1 : (1 : Fin 3) ∈ A <;>
    by_cases h2 : (2 : Fin 3) ∈ A <;>
    simp [cutDemand, cutCapacity, Crosses, Splits, Fin.sum_univ_three, Fin.exists_fin_succ,
      h0, h1, h2] <;> norm_num

/-- In the triangle the slice bound is an equality for every projection `t`. -/
theorem triangle_sum_eq_width (t : Fin 3 → ℝ) :
    ∑ e : Fin 3, 1 / 2 * |t e - t (e + 1)| = width univ t := by
  apply le_antisymm
  · have h01 := abs_sub_le_width (Finset.mem_univ (0 : Fin 3)) (Finset.mem_univ 1) t
    have h12 := abs_sub_le_width (Finset.mem_univ (1 : Fin 3)) (Finset.mem_univ 2) t
    have h20 := abs_sub_le_width (Finset.mem_univ (2 : Fin 3)) (Finset.mem_univ 0) t
    have := three_abs_le h01 h12 h20
    simp only [Fin.sum_univ_three]
    norm_num
    linarith
  · have key := sum_mul_width_le (fun e : Fin 3 => e) (fun e => e + 1) (fun _ => 1 / 2)
      (fun _ : Fin 1 => (univ : Finset (Fin 3))) (fun _ => 1) t (fun τ => triangle_feasible _)
    simpa using key

end

end EnergyLib.SliceBound
