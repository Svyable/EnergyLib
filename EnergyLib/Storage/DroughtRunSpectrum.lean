-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.DroughtRuns
import Mathlib.Tactic

/-!
# Exact ambiguity from a known number of positive drought runs

The interval below is a complete integer spectrum, not merely separate
extremal examples. n counts dark slots and r counts dark runs. The
condition n ≤ r*M is equivalent to ceil(n/r) ≤ M for r>0, and the
other condition is M ≤ n-r+1. We retain the multiplication form.

With a common padded block length day>n, every run is nonempty and
every block has a bright reset separator. Thus all such traces have
the same cyclic one-step count table. The four counts are obtained
by adding the within-block dark→dark count l-1, one dark→bright,
the within-block bright→bright count day-l-1 and one bright→dark
at the following block boundary. No probability or data claim is made.
-/

@[expose] public section
namespace EnergyLib.Storage.DroughtRuns

/-- Positive integer runs with prescribed count, total, and attained maximum. -/
def HasMaximum (n r M : ℕ) : Prop :=
  ∃ xs : List ℕ, xs.length = r ∧ xs.sum = n ∧
    (∀ x ∈ xs, 0 < x ∧ x ≤ M) ∧ M ∈ xs

private theorem sum_le_mul (xs : List ℕ) (M : ℕ)
    (h : ∀ x ∈ xs, x ≤ M) : xs.sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem length_le_sum (xs : List ℕ) (h : ∀ x ∈ xs, 0 < x) :
    xs.length ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.sum_cons, List.length_cons]
    omega

private theorem chosen_le_sum (xs : List ℕ) (M : ℕ)
    (h : ∀ x ∈ xs, 0 < x) (hm : M ∈ xs) : M + xs.length ≤ xs.sum + 1 := by
  induction xs with
  | nil => simp at hm
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht : ∀ y ∈ xs, 0 < y := fun y hy => h y (by simp [hy])
    rcases List.mem_cons.mp hm with e | e
    · subst x
      have b := length_le_sum xs ht
      simp only [List.sum_cons, List.length_cons]
      omega
    · have b := ih ht e
      simp only [List.sum_cons, List.length_cons]
      omega

/-- Every total between r and r*M can be distributed into positive parts
bounded by M. The explicit first part is min(M,n-r+1). -/
theorem positive_parts (r n M : ℕ) (hM : 0 < M) (hl : r ≤ n)
    (hu : n ≤ r * M) :
    ∃ xs : List ℕ, xs.length = r ∧ xs.sum = n ∧ ∀ x ∈ xs, 0 < x ∧ x ≤ M := by
  induction r generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using hu
    subst n
    exact ⟨[], rfl, rfl, by simp⟩
  | succ r ih =>
    let x := min M (n - r)
    have hx : 0 < x := by
      dsimp [x]
      omega
    have hxM : x ≤ M := min_le_left _ _
    have hxn : x ≤ n - r := min_le_right _ _
    have hrem : r ≤ n - x := by omega
    have hupper : n - x ≤ r * M := by
      rw [Nat.succ_mul] at hu
      rcases le_total M (n - r) with h | h
      · have e : x = M := min_eq_left h
        omega
      · have e : x = n - r := min_eq_right h
        have hm : r ≤ r * M := by
          simpa using Nat.mul_le_mul_left r (show 1 ≤ M by omega)
        omega
    obtain ⟨xs, hlen, hsum, hxall⟩ := ih (n - x) hrem hupper
    refine ⟨x :: xs, by simp [hlen], ?_, ?_⟩
    · simp only [List.sum_cons, hsum]
      omega
    · intro y hy
      rcases List.mem_cons.mp hy with e | e
      · subst y
        exact ⟨hx, hxM⟩
      · exact hxall y e

/-- Exact spectrum: every allowed maximum is attained, including r=1. -/
theorem maximum_iff (n r M : ℕ) :
    HasMaximum n r M ↔
      0 < r ∧ 0 < M ∧ n ≤ r * M ∧ M + r ≤ n + 1 := by
  constructor
  · rintro ⟨xs, hlen, hsum, h, hM⟩
    have hr : 0 < xs.length := by
      cases xs with
      | nil => simp at hM
      | cons x xs => simp
    have b := sum_le_mul xs M (fun x hx => (h x hx).2)
    have c := chosen_le_sum xs M (fun x hx => (h x hx).1) hM
    rw [hlen] at hr b c
    rw [hsum] at b c
    exact ⟨hr, (h M hM).1, b, c⟩
  · rintro ⟨hr, hM, hb, hc⟩
    have hmul : r * M = (r - 1) * M + M := by
      calc
        _ = (r - 1 + 1) * M := by congr 1; omega
        _ = _ := by simp [Nat.add_mul]
    have hlow : r - 1 ≤ n - M := by omega
    have hhigh : n - M ≤ (r - 1) * M := by omega
    obtain ⟨ys, hlen, hsum, hy⟩ := positive_parts (r - 1) (n - M) M hM hlow hhigh
    refine ⟨M :: ys, ?_, ?_, ?_, by simp⟩
    · simp only [List.length_cons, hlen]
      omega
    · simp only [List.sum_cons, hsum]
      omega
    · intro x hx
      rcases List.mem_cons.mp hx with e | e
      · subst x
        exact ⟨hM, le_rfl⟩
      · exact hy x e

/-- Ordered list positions over the finite horizon, without inventing another
trace carrier. The fallback is outside the horizon and is a known menu member. -/
def listedRun (xs : List ℕ) (M : ℕ) (hM : M ∈ xs) (q : ℕ) : {x // x ∈ xs} :=
  if h : q < xs.length then ⟨xs[q], List.get_mem xs ⟨q, h⟩⟩ else ⟨M, hM⟩

theorem listed_trace_capacity_iff {xs : List ℕ} {M day : ℕ}
    (hxs : ∀ x ∈ xs, 0 < x ∧ x ≤ M) (hM : M ∈ xs) (hday : M < day)
    {loss gain reserve capacity : ℝ} (hl : 0 ≤ loss) (hg : 0 ≤ gain)
    (hr : (M : ℝ) * loss ≤ gain) :
    (∃ initial spill state, SpillFeasible (xs.length * day) reserve capacity initial
      (dayTrace day (listedRun xs M hM) (fun a => block a.val loss gain)) spill state) ↔
      reserve + (M : ℝ) * loss ≤ capacity := by
  have hd : ∀ a : {x // x ∈ xs}, a.val < day :=
    fun a => (hxs a.val a.property).2.trans_lt hday
  have hm : ∀ a : {x // x ∈ xs}, a.val ≤ M :=
    fun a => (hxs a.val a.property).2
  have hg' : ∀ a : {x // x ∈ xs}, (a.val : ℝ) * loss ≤ gain :=
    fun a => (mul_le_mul_of_nonneg_right (by exact_mod_cast hm a) hl).trans hr
  obtain ⟨q, hq, he⟩ := List.mem_iff_getElem.mp hM
  exact trace_capacity_iff (fun a : {x // x ∈ xs} => a.val) (listedRun xs M hM)
    (by omega) hd hm ⟨q, hq, by simp [listedRun, hq, he]⟩ hl hg hg'

/-- The count table represented by the four kinds of cyclic block edges.
Coordinates are dark→dark, dark→bright, bright→dark, bright→bright. -/
def pairCounts (day : ℕ) (xs : List ℕ) : ℕ × ℕ × ℕ × ℕ :=
  ((xs.map (fun l => l - 1)).sum, xs.length, xs.length,
    (xs.map (fun l => day - l - 1)).sum)

theorem pair_counts (day : ℕ) (xs : List ℕ)
    (h : ∀ x ∈ xs, 0 < x ∧ x < day) :
    pairCounts day xs =
      (xs.sum - xs.length, xs.length, xs.length, xs.length * day - xs.sum - xs.length) := by
  have hdd : (xs.map (fun l => l - 1)).sum + xs.length = xs.sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := (h x (by simp)).1
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have hbb : (xs.map (fun l => day - l - 1)).sum + xs.sum + xs.length =
      xs.length * day := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := (h x (by simp)).2
      have ht := ih (fun y hy => h y (by simp [hy]))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      omega
  have ha : (xs.map (fun l => l - 1)).sum = xs.sum - xs.length := by omega
  have hb : (xs.map (fun l => day - l - 1)).sum =
      xs.length * day - xs.sum - xs.length := by omega
  simp [pairCounts, ha, hb]

/-- A least capacity on the native all-order model from a concrete run list.
The subtype is a menu of run lengths; duplicate runs remain in the list for
the counting theorem but do not change the native feasibility test. -/
theorem list_capacity_iff {n r M day : ℕ} {xs : List ℕ} (_hlen : xs.length = r)
    (_hsum : xs.sum = n) (hxs : ∀ x ∈ xs, 0 < x ∧ x ≤ M) (hM : M ∈ xs)
    (hday : M < day) {loss gain reserve capacity : ℝ}
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hr : (M : ℝ) * loss ≤ gain) :
    AllOrders day reserve capacity
      (fun (a : {x // x ∈ xs}) k => if k < a.val then loss else 0)
      (fun (a : {x // x ∈ xs}) k => if k < a.val then 0 else gain) ↔
      reserve + (M : ℝ) * loss ≤ capacity := by
  have hd : ∀ a : {x // x ∈ xs}, a.val < day := fun a => (hxs a.val a.property).2.trans_lt hday
  have hlr : ∀ a : {x // x ∈ xs}, (a.val : ℝ) * loss ≤ gain :=
    fun a => (mul_le_mul_of_nonneg_right (by exact_mod_cast (hxs a.val a.property).2) hl).trans hr
  rw [all_orders_iff (fun a : {x // x ∈ xs} => a.val) (by omega) hd hl hg hlr]
  constructor
  · intro h
    exact h ⟨M, hM⟩
  · intro h a
    have b := mul_le_mul_of_nonneg_right (show (a.val : ℝ) ≤ M by
      exact_mod_cast (hxs a.val a.property).2) hl
    linarith only [h, b]

/-- The separation grows without a constant bound even when the number of runs
and the exact dark-slot total are known. For n=r² the balanced maximum is r,
and the concentrated maximum is r²-r+1. Their ratio is at least r-1. -/
theorem square_family {r : ℕ} (hr : 0 < r) :
    HasMaximum (r * r) r r ∧ HasMaximum (r * r) r (r * r - r + 1) := by
  have hbase : r ≤ r * r := by
    simpa using Nat.mul_le_mul_left r (show 1 ≤ r by omega)
  have htwo : r + r ≤ r * r + 1 := by
    by_cases h : r = 1
    · simp [h]
    · have b := Nat.mul_le_mul_left r (show 2 ≤ r by omega)
      omega
  have hlarge : r ≤ r * r - r + 1 := by omega
  refine ⟨(maximum_iff _ _ _).mpr ⟨hr, hr, le_rfl, htwo⟩,
    (maximum_iff _ _ _).mpr ⟨hr, by omega, ?_, by omega⟩⟩
  exact Nat.mul_le_mul_left r hlarge

/-- Exact same-count counterexample; the block length five pads all bright
slots to the same total, rather than changing the number of observations. -/
theorem same_counts : pairCounts 5 [2, 2] = pairCounts 5 [1, 3] ∧
    HasMaximum 4 2 2 ∧ HasMaximum 4 2 3 := by
  constructor
  · decide
  · exact ⟨(maximum_iff 4 2 2).mpr (by decide), (maximum_iff 4 2 3).mpr (by decide)⟩

end EnergyLib.Storage.DroughtRuns
