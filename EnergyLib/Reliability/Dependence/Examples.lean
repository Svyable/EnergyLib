-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Dependence.Shortage
public import EnergyLib.Reliability.Dependence.Regimes
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sharp examples and a necessary hypothesis

Two sources with `n` equally likely levels show that the constants in the
square-root law and the one-half gap cannot be improved. One of them gives two
systems with equal marginals that need 0 and 12 units of reserve. A matching
event on the diagonal shows why lower output must never help.
-/

@[expose] public noncomputable section
namespace EnergyLib.Reliability.Dependence

open Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Output is strictly short of demand. Exactly meeting demand is not a shortfall. -/
@[reducible] def Short (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) (i : ι) (j : κ) : Prop := w i + s j < D

instance (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) (i : ι) (j : κ) : Decidable (Short w s D i j) :=
  Real.decidableLT _ _

omit [Fintype ι] [Fintype κ] in
theorem downward_short (w : ι → ℝ) (s : κ → ℝ) (D : ℝ) : Downward w s (Short w s D) :=
  fun _ _ _ _ hi hj h => lt_of_le_of_lt (add_le_add hi hj) h

/-- Equal masses on `n` levels. -/
def even (n : ℕ) (_ : Fin n) : ℝ := (n : ℝ)⁻¹

theorem masses_even {n : ℕ} (hn : 0 < n) : Masses (even n) :=
  ⟨fun _ => by unfold even; positivity, by
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp [even, this]⟩

/-- Output level `i` of a source. -/
def level (n : ℕ) (i : Fin n) : ℝ := (i : ℕ)

theorem short_level {n m : ℕ} (i j : Fin n) :
    Short (level n) (level n) m i j ↔ (i : ℕ) + j < m := by
  unfold Short level
  exact_mod_cast Iff.rfl

theorem sum_even_lt {n m : ℕ} (hm : m ≤ n) :
    (∑ j : Fin n, if (j : ℕ) < m then even n j else 0) = (m : ℝ) / n := by
  unfold even
  rw [← sum_filter, sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
  congr 2
  rw [Fin.card_filter_val_lt, min_eq_right hm]

/-- Cut at level `i`. -/
theorem cut_even {n m : ℕ} (hm : m ≤ n) (i : Fin n) :
    cut (even n) (even n) (level n) (Short (level n) (level n) m) i =
      ((i : ℕ) + (m - i : ℕ) : ℝ) / n := by
  have h1 : (∑ k : Fin n, if level n k < level n i then even n k else 0) = ((i : ℕ) : ℝ) / n := by
    rw [← sum_even_lt i.2.le]
    exact sum_congr rfl fun k _ => by simp [level]
  have h2 : (∑ j : Fin n, if Short (level n) (level n) m i j then even n j else 0) =
      ((m - i : ℕ) : ℝ) / n := by
    rw [← sum_even_lt ((Nat.sub_le m i).trans hm)]
    refine sum_congr rfl fun j _ => ?_
    have : Short (level n) (level n) m i j ↔ (j : ℕ) < m - i := by rw [short_level]; omega
    simp only [this]
  rw [cut, h1, h2, add_div]

/-- The worst case over all joint laws is `m / n`. -/
theorem worst_even {n m : ℕ} [NeZero n] (hm : m ≤ n) :
    worst (even n) (even n) (level n) (Short (level n) (level n) m) = (m : ℝ) / n := by
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  refine le_antisymm ?_ (le_min ?_ (le_inf' _ _ fun i _ => ?_))
  · refine (worst_le_cut (0 : Fin n)).trans (le_of_eq ?_)
    rw [cut_even hm]
    simp
  · rw [div_le_one hn]; exact_mod_cast hm
  · rw [cut_even hm]
    gcongr
    have : m ≤ (i : ℕ) + (m - i) := by omega
    exact_mod_cast this

/-- Under independence the same event has mass `m (m + 1) / (2 n²)`. -/
theorem independent_even {n m : ℕ} (hm : m ≤ n) :
    independentMass (even n) (even n) (Short (level n) (level n) m) =
      (m * (m + 1) : ℝ) / (2 * n ^ 2) := by
  have h1 : independentMass (even n) (even n) (Short (level n) (level n) m) =
      ∑ i : Fin n, (n : ℝ)⁻¹ * (((m - i : ℕ) : ℝ) / n) := by
    unfold independentMass eventMass
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_even_lt ((Nat.sub_le m i).trans hm), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have : Short (level n) (level n) m i j ↔ (j : ℕ) < m - i := by rw [short_level]; omega
    simp only [this]
    split_ifs <;> simp [even]
  have h2 : ∀ k l : ℕ, (∑ i ∈ range (k + l), ((k - i : ℕ) : ℝ)) = k * (k + 1) / 2 := by
    intro k l
    induction l with
    | zero =>
      induction k with
      | zero => simp
      | succ k ih =>
        rw [add_zero, sum_range_succ', sum_congr rfl fun i _ => by rw [Nat.add_sub_add_right]]
        rw [add_zero] at ih
        rw [ih]
        push_cast
        ring
    | succ l ih => rw [← add_assoc, sum_range_succ, ih, Nat.sub_eq_zero_of_le (by omega)]; simp
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [h1, Fin.sum_univ_eq_sum_range (fun i => ((m + l : ℕ) : ℝ)⁻¹ * (((m - i : ℕ) : ℝ) / (m + l : ℕ))),
    ← mul_sum, ← sum_div, h2]
  rcases Nat.eq_zero_or_pos (m + l) with h | h
  · simp [h]
  · have : ((m + l : ℕ) : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp

/-- **The constant two is sharp.** No smaller constant bounds the squared worst
case by the independent mass. -/
theorem two_is_sharp {c : ℝ} (hc : c < 2) : ∃ (n m : ℕ) (_ : NeZero n), m ≤ n ∧
    c * independentMass (even n) (even n) (Short (level n) (level n) m) <
      worst (even n) (even n) (level n) (Short (level n) (level n) m) ^ 2 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / (2 - c))
  have hc' : 0 < 2 - c := by linarith
  have h0 : (0 : ℝ) < n := (div_pos two_pos hc').trans hn
  have h0' : 0 < n := by exact_mod_cast h0
  refine ⟨n, n, ⟨h0'.ne'⟩, le_rfl, ?_⟩
  have : NeZero n := ⟨h0'.ne'⟩
  rw [worst_even le_rfl, independent_even le_rfl, div_self h0.ne', one_pow]
  rw [div_lt_iff₀ hc'] at hn
  rw [← mul_div_assoc, div_lt_one (by positivity)]
  nlinarith

/-- **The one-half gap is sharp.** -/
theorem half_is_sharp {c : ℝ} (hc : c < 1 / 2) : ∃ (n : ℕ) (_ : NeZero n),
    c < worst (even n) (even n) (level n) (Short (level n) (level n) n) -
      independentMass (even n) (even n) (Short (level n) (level n) n) := by
  have hc' : 0 < 1 / 2 - c := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * (1 / 2 - c)))
  have h0 : (0 : ℝ) < n := (by positivity : (0 : ℝ) < 1 / (2 * (1 / 2 - c))).trans hn
  have h0' : 0 < n := by exact_mod_cast h0
  refine ⟨n, ⟨h0'.ne'⟩, ?_⟩
  have : NeZero n := ⟨h0'.ne'⟩
  rw [worst_even le_rfl, independent_even le_rfl, div_self h0.ne', lt_sub_iff_add_lt',
    ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at hn
  nlinarith

/-! ### Equal marginals, reserve 0 or 12 -/

/-- Least nonnegative reserve that keeps the shortfall probability within `ε`. -/
def NeedsReserve (P : ι → κ → ℝ) (w : ι → ℝ) (s : κ → ℝ) (D ε R : ℝ) : Prop :=
  IsLeast {R | 0 ≤ R ∧ eventMass P (Short w s (D - R)) ≤ ε} R

theorem eventMass_mono {a : ι → ℝ} {b : κ → ℝ} {P : ι → κ → ℝ} (hP : Joint a b P)
    {A B : ι → κ → Prop} [∀ i j, Decidable (A i j)] [∀ i j, Decidable (B i j)]
    (h : ∀ i j, A i j → B i j) : eventMass P A ≤ eventMass P B :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => by
    by_cases hA : A i j
    · simp [hA, h i j hA]
    · rw [ite_eq_right hA]; split_ifs; exacts [hP.nonneg i j, le_rfl]

/-- **The price of assuming independence.** Wind and solar each have 100
equally likely levels, demand is 13, and the tolerance is one percent. The
independent system needs no reserve. A system with the same marginals needs 12. -/
theorem same_marginals_zero_or_twelve :
    NeedsReserve (fun i j => even 100 i * even 100 j) (level 100) (level 100) 13 (1 / 100) 0 ∧
      ∃ P, Joint (even 100) (even 100) P ∧
        NeedsReserve P (level 100) (level 100) 13 (1 / 100) 12 := by
  have hm := masses_even (n := 100) (by norm_num)
  constructor
  · refine ⟨⟨le_rfl, ?_⟩, fun R hR => hR.1⟩
    have h := independent_even (n := 100) (m := 13) (by norm_num)
    rw [independentMass] at h
    push_cast at h
    rw [sub_zero, h]
    norm_num
  · obtain ⟨P, hP, h⟩ := (worst_isGreatest hm hm
      (downward_short (level 100) (level 100) (2 : ℕ))).1
    rw [worst_even (by norm_num)] at h
    refine ⟨P, hP, ⟨by norm_num, ?_⟩, fun R hR => ?_⟩
    · have h1 := eventMass_le_worst hP hm (downward_short (level 100) (level 100) (1 : ℕ))
      rw [worst_even (by norm_num)] at h1
      push_cast at h1
      norm_num at h1 ⊢
      exact h1
    · by_contra! hc
      have h2 := eventMass_mono hP (A := Short (level 100) (level 100) (2 : ℕ))
        (B := Short (level 100) (level 100) (13 - R)) fun i j hij => by
          rw [short_level] at hij
          have : ((i : ℕ) : ℝ) + (j : ℕ) ≤ 1 := by exact_mod_cast Nat.lt_succ_iff.1 hij
          change level 100 i + level 100 j < _
          unfold level
          linarith
      have h3 := hR.2
      rw [h] at h2
      norm_num at h2 h3
      linarith

/-! ### The hypothesis that lower output never helps -/

/-- Independent mass of "both sources at the same level". -/
theorem diagonal_independent (n : ℕ) :
    independentMass (even n) (even n) (fun i j => i = j) = (n : ℝ)⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | h
  · simp [independentMass, eventMass]
  · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    simp [independentMass, eventMass, even, this]

/-- **Falsifier.** For an event that is not downward, no function of the
independent mass works: it tends to zero while another joint law gives one. -/
theorem diagonal_coupled {n : ℕ} (hn : 0 < n) : ∃ P, Joint (even n) (even n) P ∧
    eventMass P (fun i j => i = j) = 1 := by
  refine ⟨fun i j => if i = j then even n i else 0, ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩, ?_⟩
  · split_ifs; exacts [(masses_even hn).nonneg i, le_rfl]
  · simp
  · simp [even]
  · simpa [eventMass] using (masses_even hn).total

/-! ### A regime label worth 45 points -/

/-- Night has no wind one hour in ten. By day wind is absent nine in ten. -/
def regimeWind : Bool → Bool → ℝ
  | false, false => 1 / 10
  | false, true => 9 / 10
  | true, false => 9 / 10
  | true, true => 1 / 10

/-- Night never has sun. By day it is absent one hour in ten. -/
def regimeSun : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, false => 1 / 10
  | true, true => 9 / 10

def onOff (x : Bool) : ℝ := if x then 1 else 0

def halves (_ : Bool) : ℝ := 1 / 2

/-- Pooled marginals allow any shortfall probability from 5 to 50 percent.
Knowing the regime of each hour leaves 5 to 10 percent. -/
theorem regime_example :
    worst (pool halves regimeWind) (pool halves regimeSun) onOff (Short onOff onOff 1) = 1 / 2 ∧
      1 - worst (pool halves regimeWind) (pool halves regimeSun) (-onOff)
        (fun i j => ¬ Short onOff onOff 1 i j) = 1 / 20 ∧
      ∑ z, halves z * worst (regimeWind z) (regimeSun z) onOff (Short onOff onOff 1) = 1 / 10 ∧
      ∑ z, halves z * (1 - worst (regimeWind z) (regimeSun z) (-onOff)
        fun i j => ¬ Short onOff onOff 1 i j) = 1 / 20 := by
  have u : (univ : Finset Bool) = {false, true} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [worst, cut, pool, halves, regimeWind, regimeSun, onOff, Short, u] <;> norm_num

end EnergyLib.Reliability.Dependence
