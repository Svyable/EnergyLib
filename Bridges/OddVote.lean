-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.NoisyWarning
public import MathEconLib.Optimization.FiniteLP

/-!
# Robust majority design from two moments

The LP columns are failure counts, not bit strings. Each column can be
realized by failing the first j copies. Moments average over positions
and distinct ordered pairs. No assumption of independent errors.
-/
@[expose] public noncomputable section
namespace EnergyLib.OddVote
open MathEconLib.Optimization
open EnergyLib.NoisyWarning

abbrev Count (k : ℕ) := Fin (2*k+2)

variable (k : ℕ) (b q : ℝ)

def rows : Matrix (Fin 3) (Count k) ℝ := Matrix.of fun i j =>
  ![1, (j.val : ℝ), (j.val : ℝ)*((j.val : ℝ)-1)] i

def moments : Fin 3 → ℝ :=
  ![1, (2*(k:ℝ)+1)*b, (2*(k:ℝ)+1)*(2*(k:ℝ))*q]

def loss (j : Count k) : ℝ := if k < j.val then 1 else 0

def Law (x : Count k → ℝ) : Prop :=
  FiniteLP.Balanced (0 : Matrix Unit (Count k) ℝ) 0 (rows k) (moments k b q) x

def Possible : Prop := ∃ x, Law k b q x

theorem mass {x : Count k → ℝ} (h : Law k b q x) : ∑ j, x j = 1 := by
  simpa [rows, moments, Matrix.mulVec, dotProduct] using h.2 0

theorem probability {x : Count k → ℝ} (h : Law k b q x) :
    dotProduct (loss k) x ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (by unfold loss; split <;> norm_num) (h.1.1 j)
  · rw [← mass k b q h]
    apply Finset.sum_le_sum
    intro j _
    simp only [loss]
    split
    · simp
    · simpa using h.1.1 j

theorem markov {x : Count k → ℝ} (h : Law k b q x) :
    ((k:ℝ)+1) * dotProduct (loss k) x ≤ (2*(k:ℝ)+1)*b := by
  have mean : ∑ j, (j.val:ℝ)*x j = (2*(k:ℝ)+1)*b := by
    simpa [rows, moments, Matrix.mulVec, dotProduct] using h.2 1
  rw [← mean, dotProduct, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (h.1.1 j)
  unfold loss
  split
  · rename_i hj
    rw [mul_one]
    exact_mod_cast (show k+1 ≤ j.val from hj)
  · simp

def worst := sSup {v : ℝ | ∃ x, Law k b q x ∧ v = dotProduct (loss k) x}

/-- The dual is a quadratic in the failure count majorizing the vote indicator. -/
theorem sharp (ok : Possible k b q) :
    ∃ x z, Law k b q x ∧ (∀ j, loss k j ≤ (rows k).transpose.mulVec z j) ∧
      worst k b q = dotProduct (loss k) x ∧
      worst k b q = dotProduct (moments k b q) z ∧
      ∀ y, Law k b q y → dotProduct (loss k) y ≤ worst k b q := by
  obtain ⟨a, ha⟩ := ok
  unfold Law at ha
  obtain ⟨x, p, z, hx, hp, he⟩ := FiniteLP.strong_mixed (c := loss k) ha
    ⟨1, fun y hy => (probability k b q hy).2⟩
  have top (y) (hy : Law k b q y) : dotProduct (loss k) y ≤ dotProduct (loss k) x :=
    (FiniteLP.weak_mixed hy hp).trans_eq he.symm
  have hw : worst k b q = dotProduct (loss k) x := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨x, hx, rfl⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact top y hy
  refine ⟨x, z, hx, ?_, hw, ?_, fun y hy => (top y hy).trans_eq hw.symm⟩
  · intro j
    simpa using hp.2 j
  · rw [hw, he]
    simp

theorem certificate {x : Count k → ℝ} {z : Fin 3 → ℝ}
    (hx : Law k b q x) (hz : ∀ j, loss k j ≤ (rows k).transpose.mulVec z j)
    (eq : dotProduct (loss k) x = dotProduct (moments k b q) z) :
    worst k b q = dotProduct (loss k) x := by
  obtain ⟨y, _, hy, _, hw, _, top⟩ := sharp k b q ⟨x,hx⟩
  have h : FiniteLP.Supports (0 : Matrix Unit (Count k) ℝ) (rows k) (loss k) 0 z :=
    ⟨fun _ => le_rfl, fun j => by simpa using hz j⟩
  apply le_antisymm _ (top x hx)
  rw [hw, eq]
  simpa using FiniteLP.weak_mixed hy h

theorem safe_error (ok : Possible k b q) (hb : b ≤ 1/4) :
    worst k b q ∈ Set.Icc (0:ℝ) (1/2) := by
  obtain ⟨x, _, hx, _, hw, _⟩ := sharp k b q ok
  rw [hw]
  refine ⟨(probability k b q hx).1, ?_⟩
  have hk : 0 ≤ (k:ℝ) := by positivity
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)+1 by positivity)
  linarith [markov k b q hx, mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*(k:ℝ)+1 by positivity)]

theorem single (hb : 0 ≤ b) (hu : b ≤ 1) : Possible 0 b q := by
  let x : Count 0 → ℝ := ![1-b,b]
  refine ⟨x, ⟨?_, ?_⟩, ?_⟩
  · intro i
    fin_cases i <;> norm_num [x] <;> linarith
  · intro i
    simp
  · intro i
    have sum2 (f : Count 0 → ℝ) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f
    simp only [Matrix.mulVec, dotProduct, sum2]
    fin_cases i <;> norm_num [rows, moments, x]

variable (D H p V s τ : ℝ)
def bill (v : ℝ) := EnergyLib.NoisyWarning.frontier D H p V (delivered s v)
def total := bill D H p V s (worst k b q) + (2*(k:ℝ)+1)*τ

theorem monotone (hh : 0 ≤ H) (hv : 0 ≤ V) (hs : s ≤ 1/2) :
    Monotone (bill D H p V s) := by
  intro u v huv
  have h : delivered s u ≤ delivered s v := by
    unfold delivered
    linarith [mul_nonneg (show 0 ≤ 1-2*s by linarith) (sub_nonneg.mpr huv)]
  unfold bill EnergyLib.NoisyWarning.frontier
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (min_le_min le_rfl (mul_le_mul_of_nonneg_right h hv)) hh)

/-- The worst feasible count law also attains the worst operating bill. -/
theorem worst_bill (ok : Possible k b q) (hh : 0 ≤ H) (hv : 0 ≤ V) (hs : s ≤ 1/2) :
    IsGreatest {w : ℝ | ∃ x, Law k b q x ∧
      w = bill D H p V s (dotProduct (loss k) x) + (2*(k:ℝ)+1)*τ}
      (total k b q D H p V s τ) := by
  obtain ⟨x, _, hx, _, hw, _, top⟩ := sharp k b q ok
  unfold total
  constructor
  · exact ⟨x, hx, by rw [hw]⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact add_le_add (monotone D H p V s hh hv hs (top y hy)) le_rfl

theorem cutoff (ok : Possible k b q) (hh : 0 ≤ H) (hv : 0 ≤ V) (hs : s ≤ 1/2)
    (h : total k b q D H p V s τ ≤ total 0 b q D H p V s τ) :
    2*(k:ℝ)*τ ≤ bill D H p V s (worst 0 b q) - bill D H p V s 0 := by
  obtain ⟨x, _, hx, _, hw, _⟩ := sharp k b q ok
  have hn : 0 ≤ worst k b q := hw.symm ▸ (probability k b q hx).1
  unfold total at h
  push_cast at h
  linarith [monotone D H p V s hh hv hs hn]

/-- Optimize over every feasible odd count, with no exogenous maximum. -/
theorem optimum (hb : 0 ≤ b) (hu : b ≤ 1) (hh : 0 ≤ H) (hv : 0 ≤ V)
    (hs : s ≤ 1/2) (ht : 0 < τ) :
    ∃ i, Possible i b q ∧ ∀ j, Possible j b q →
      total i b q D H p V s τ ≤ total j b q D H p V s τ := by
  classical
  let f := fun j => total j b q D H p V s τ
  let gap := bill D H p V s (worst 0 b q) - bill D H p V s 0
  obtain ⟨N, hn⟩ := exists_nat_gt (gap / (2*τ))
  let pool := (Finset.range (N+1)).filter fun j => Possible j b q
  have zero : 0 ∈ pool := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.zero_lt_succ _), single b q hb hu⟩
  obtain ⟨i, hi, low⟩ := Finset.exists_min_image pool f ⟨0, zero⟩
  refine ⟨i, (Finset.mem_filter.mp hi).2, fun j hj => ?_⟩
  rcases le_total (f 0) (f j) with h | h
  · exact (low 0 zero).trans h
  · have hjb : 2*(j:ℝ)*τ ≤ gap := cutoff j b q D H p V s τ hj hh hv hs h
    have bound := (div_lt_iff₀ (show 0 < 2*τ by positivity)).mp hn
    have small : (j:ℝ) < N := by
      apply lt_of_mul_lt_mul_right _ ht.le
      linarith
    have jl : j < N := by exact_mod_cast small
    exact low j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt jl), hj⟩)

/- Zero average pair covariance does not justify an independent model.
At b = 1/5 and q = 1/25 five copies are strictly worse than three. -/
set_option maxHeartbeats 1200000 in
theorem reversal :
    worst 1 (1/5) (1/25) < worst 2 (1/5) (1/25) := by
  have sum4 (f : Count 1 → ℝ) : ∑ j, f j = f 0 + (f 1 + (f 2 + f 3)) := by
    change (∑ i : Fin 4, f i) = _
    simp [Fin.sum_univ_succ]
  have sum6 (f : Count 2 → ℝ) :
      ∑ j, f j = f 0 + (f 1 + (f 2 + (f 3 + (f 4 + f 5)))) := by
    change (∑ i : Fin 6, f i) = _
    simp [Fin.sum_univ_succ]
  let x : Count 1 → ℝ := ![13/25, 9/25, 3/25, 0]
  let y : Count 2 → ℝ := ![4/15, 3/5, 0, 2/15, 0, 0]
  have hx : Law 1 (1/5) (1/25) x := by
    refine ⟨⟨?_, fun _ => by simp⟩, ?_⟩
    · intro j
      fin_cases j <;> norm_num [x]
    · intro i
      simp only [Matrix.mulVec, dotProduct, sum4]
      fin_cases i <;> norm_num [rows, moments, x]
  have hy : Law 2 (1/5) (1/25) y := by
    refine ⟨⟨?_, fun _ => by simp⟩, ?_⟩
    · intro j
      fin_cases j <;> norm_num [y]
    · intro i
      simp only [Matrix.mulVec, dotProduct, sum6]
      fin_cases i <;> norm_num [rows, moments, y]
  let z : Fin 3 → ℝ := ![0,0,1/2]
  have hx' : worst 1 (1/5) (1/25) = dotProduct (loss 1) x := by
    apply certificate 1 (1/5) (1/25) (z := z) hx
    · intro j
      fin_cases j <;> norm_num [rows, loss, z, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    · simp only [dotProduct, sum4]
      norm_num [loss, x, z, moments, Count, dotProduct, Fin.sum_univ_succ]
  obtain ⟨_, _, _, _, _, _, top⟩ := sharp 2 (1/5) (1/25) ⟨y, hy⟩
  rw [hx']
  apply lt_of_lt_of_le _ (top y hy)
  simp only [dotProduct, sum4, sum6]
  norm_num [loss, x, y]

end EnergyLib.OddVote
