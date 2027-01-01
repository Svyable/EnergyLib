-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Grid.ResidualMultiplicity

/-!
# Counting threshold ties from noisy reserve probes

At an isolated level, round each adjacent drop separately. Both are multiples
of the step. A shared middle reading can therefore tolerate strictly less than
a quarter step of error, just like the endpoints. All readings use the same
units as an individual residual. The error is on the aggregate value.
-/

@[expose] public noncomputable section
namespace EnergyLib.Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {d : ι → ℝ} {C f : ι → ι → ℝ}

/-- Across a gap in the residual distribution the optimal shortfall drop
is exactly the step times the number of nodes above the lower endpoint. -/
theorem island_drop (hf : Balanced d C f) (a h : ℝ) (hh : 0 < h)
    (gapFree : ∀ i, residual d f i ≤ a ∨ a + h ≤ residual d f i) :
    islandValue d C f a - islandValue d C f (a + h) =
      ((island d f a).card : ℝ) * h := by
  simp only [islandValue, island_eq hf, excess, ← Finset.sum_sub_distrib]
  calc
    _ = ∑ _i ∈ island d f a, h := by
      rw [island, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      rcases gapFree i with hi | hi
      · rw [ite_eq_right (not_lt.mpr hi), max_eq_left (sub_nonpos.mpr hi),
          max_eq_left (sub_nonpos.mpr (by linarith : residual d f i ≤ a + h))]
        ring
      · have ha : a < residual d f i := by linarith
        rw [ite_eq_left ha, max_eq_right (sub_nonneg.mpr ha.le),
          max_eq_right (sub_nonneg.mpr hi)]
        ring
    _ = _ := by simp

/-- Rounding an observed drop is unambiguous when the sum of the two
absolute measurement errors is strictly below a half step. -/
theorem drop_rounding {x y u v h : ℝ} {k : ℕ} (hh : 0 < h)
    (hk : x - y = (k : ℝ) * h) (he : |u - x| + |v - y| < h / 2) (m : ℕ) :
    |u - v - (m : ℝ) * h| < h / 2 ↔ m = k := by
  have ht : |u - v - (k : ℝ) * h| < h / 2 := by
    rw [← hk, show u - v - (x - y) = (u - x) - (v - y) by ring]
    apply lt_of_le_of_lt _ he
    rw [abs_le]
    constructor <;> linarith [le_abs_self (u - x), neg_le_abs (u - x),
      le_abs_self (v - y), neg_le_abs (v - y)]
  refine ⟨fun hm => ?_, fun hmk => by rw [hmk]; exact ht⟩
  rcases lt_trichotomy m k with h | h | h
  · have hc : (m : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [(abs_lt.mp ht).1, (abs_lt.mp hm).2, mul_le_mul_of_nonneg_right hc hh.le]
  · exact h
  · have hc : (k : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt h
    linarith only [(abs_lt.mp hm).1, (abs_lt.mp ht).2, mul_le_mul_of_nonneg_right hc hh.le]

/-- The two rounded drops exist, are unique and differ by the tie count.
The two budgets allow unequal instrument precision. -/
theorem noisy_island_count (hf : Balanced d C f) (b h : ℝ) (hh : 0 < h)
    (sep : ∀ i, residual d f i = b ∨ h ≤ |residual d f i - b|)
    (u v w : ℝ)
    (hl : |u - islandValue d C f (b - h)| + |v - islandValue d C f b| < h / 2)
    (hr : |v - islandValue d C f b| + |w - islandValue d C f (b + h)| < h / 2) :
    ∃ l r : ℕ, (∀ m : ℕ, |u - v - (m : ℝ) * h| < h / 2 ↔ m = l) ∧
      (∀ n : ℕ, |v - w - (n : ℝ) * h| < h / 2 ↔ n = r) ∧
      l = r + (Finset.univ.filter fun i => residual d f i = b).card := by
  have left := island_drop hf (b - h) h hh (by
    intro i
    rcases sep i with hi | hi
    · right; linarith
    rcases le_abs.mp hi with h₁ | h₁
    · right; linarith
    · left; linarith)
  rw [sub_add_cancel] at left
  have right := island_drop hf b h hh (by
    intro i
    rcases sep i with hi | hi
    · exact Or.inl hi.le
    rcases le_abs.mp hi with h₁ | h₁
    · right; linarith
    · left; linarith)
  refine ⟨_, _, drop_rounding hh left hl, drop_rounding hh right hr, ?_⟩
  have count := (div_eq_iff hh.ne').mp (island_multiplicity hf b h hh sep)
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_add]
  apply mul_right_cancel₀ hh.ne'
  linarith only [left, right, count]

/-- Sharpness at every scale. For step 4t, two isolated two-node grids
with different tie counts both fit the same three readings within t. -/
theorem quarter_step_collision (t : ℝ) (ht : 0 < t) :
    ∃ p q : Bool → ℝ,
      (∀ d ∈ ({p, q} : Set (Bool → ℝ)), Balanced d 0 0 ∧
        (∀ i, residual d 0 i = 4*t ∨ 4*t ≤ |residual d 0 i - 4*t|) ∧
        |13*t - islandValue d 0 0 0| ≤ t ∧
        |7*t - islandValue d 0 0 (4*t)| ≤ t ∧
        |3*t - islandValue d 0 0 (8*t)| ≤ t) ∧
      (Finset.univ.filter fun i => residual p 0 i = 4*t).card ≠
      (Finset.univ.filter fun i => residual q 0 i = 4*t).card := by
  let p : Bool → ℝ := fun i => if i then 4*t else 10*t
  let q : Bool → ℝ := fun i => if i then 0 else 12*t
  have bal (d : Bool → ℝ) : Balanced d 0 0 :=
    ⟨⟨le_rfl, le_rfl⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩
  have val (d : Bool → ℝ) (a : ℝ) :
      islandValue d 0 0 a = max 0 (d true - a) + max 0 (d false - a) := by
    rw [islandValue, island_eq (bal d)]
    simp [excess, Fintype.sum_bool, residual]
  refine ⟨p, q, ?_, ?_⟩
  · intro d hd
    refine ⟨bal d, ?_, ?_⟩
    · intro i
      have casesD : d = p ∨ d = q := hd
      rcases casesD with rfl | rfl
      · cases i
        · right
          apply le_trans _ (le_abs_self _)
          simp [residual, p] <;> linarith
        · left
          simp [residual, p]
      · right
        cases i
        · apply le_trans _ (le_abs_self _)
          simp [residual, q] <;> linarith
        · apply le_trans _ (neg_le_abs _)
          simp [residual, q]
    · have casesD : d = p ∨ d = q := hd
      rcases casesD with rfl | rfl <;>
        simp [val, p, q, abs_le, max_def] <;>
        (repeat' apply And.intro) <;> split_ifs <;> linarith
  · have hp : 0 < (Finset.univ.filter fun i => residual p 0 i = 4*t).card := by
      apply Finset.card_pos.mpr
      exact ⟨true, by simp [residual, p]⟩
    have hq : (Finset.univ.filter fun i => residual q 0 i = 4*t).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i
      cases i <;> simp [residual, q] <;> intro he <;> linarith
    rw [hq]
    exact hp.ne'

end EnergyLib.Grid
