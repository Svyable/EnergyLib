-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Storage.SwitchingDays
import Mathlib.Tactic

/-!
# Drought-run information and sharp usable storage

A dark slot has a fixed deficit and every bright slot has a fixed input
large enough to reset the store after any allowed run. A block is dark
first, with at least one bright slot afterwards. Padding every block to
the same length keeps the total bright count fixed across compositions.

Motivation: Keske, Steffen and Parsons (2026), MIT CEEPR WP 2026-03,
separate the long-run renewable availability distribution from persistence.
Here no stochastic model is assumed; the result is a finite worst-case
identification theorem, not a numerical replication of their OU model.
-/

@[expose] public section
namespace EnergyLib.Storage.DroughtRuns

noncomputable section

/-- A run of dark slots followed by bright reset slots. -/
def block (l : ℕ) (loss gain : ℝ) (k : ℕ) : ℝ :=
  if k < l then -loss else gain

theorem block_prefix (l i : ℕ) (loss gain : ℝ) :
    cumEnergy (block l loss gain) i =
      -((min i l : ℕ) : ℝ) * loss + ((i - l : ℕ) : ℝ) * gain := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [prefix_succ, ih]
    by_cases h : i < l
    · have hs : i + 1 ≤ l := h
      simp only [block, ite_eq_left h, min_eq_left h.le, min_eq_left hs,
        Nat.sub_eq_zero_of_le h.le, Nat.sub_eq_zero_of_le hs, Nat.cast_zero,
        Nat.cast_succ, zero_mul, add_zero]
      ring
    · have hle : l ≤ i := Nat.le_of_not_gt h
      have hs : l ≤ i + 1 := hle.trans (Nat.le_succ i)
      have he : i + 1 - l = (i - l) + 1 := by omega
      simp only [block, ite_eq_right h, min_eq_right hle, min_eq_right hs,
        he, Nat.cast_add, Nat.cast_one]
      ring

/-- A deficit within one block cannot exceed its total dark energy. -/
theorem block_interval (l : ℕ) {loss gain : ℝ} (hl : 0 ≤ loss) (hg : 0 ≤ gain)
    {i j : ℕ} (hij : i ≤ j) :
    cumEnergy (block l loss gain) i - cumEnergy (block l loss gain) j ≤ (l : ℝ) * loss := by
  rw [block_prefix, block_prefix]
  have hm : ((min j l : ℕ) : ℝ) ≤ l := by exact_mod_cast min_le_right j l
  have hi : 0 ≤ ((min i l : ℕ) : ℝ) := by positivity
  have hb : ((i - l : ℕ) : ℝ) ≤ ((j - l : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_le_sub_right hij l
  linarith only [mul_le_mul_of_nonneg_right hm hl, mul_nonneg hi hl,
    mul_le_mul_of_nonneg_right hb hg]

/-- One bright period suffices to repay the run; later bright periods only help. -/
theorem end_nonneg {l day : ℕ} {loss gain : ℝ} (hd : l < day) (hg : 0 ≤ gain)
    (hr : (l : ℝ) * loss ≤ gain) : 0 ≤ cumEnergy (block l loss gain) day := by
  rw [block_prefix, min_eq_right hd.le]
  have h : (1 : ℝ) ≤ ((day - l : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ day - l by omega)
  linarith only [mul_le_mul_of_nonneg_right h hg, hr]

/-- The end of a reset block dominates every earlier prefix. -/
theorem prefix_le_end {l day i : ℕ} {loss gain : ℝ} (hd : l < day) (hi : i ≤ day)
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hr : (l : ℝ) * loss ≤ gain) :
    cumEnergy (block l loss gain) i ≤ cumEnergy (block l loss gain) day := by
  by_cases h : i ≤ l
  · have hh : cumEnergy (block l loss gain) i ≤ 0 := by
      rw [block_prefix, min_eq_left h, Nat.sub_eq_zero_of_le h]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      linarith only [mul_nonneg (show 0 ≤ (i : ℝ) by positivity) hl]
    exact hh.trans (end_nonneg hd hg hr)
  · have hb : l ≤ i := by omega
    rw [block_prefix, block_prefix, min_eq_right hb, min_eq_right hd.le]
    have hsub : ((i - l : ℕ) : ℝ) ≤ ((day - l : ℕ) : ℝ) := by
      exact_mod_cast Nat.sub_le_sub_right hi l
    linarith only [mul_le_mul_of_nonneg_right hsub hg]

theorem block_drawdown {l day : ℕ} {loss gain : ℝ} (hd : l ≤ day)
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) :
    maxDrawdown (block l loss gain) day = (l : ℝ) * loss := by
  apply le_antisymm
  · exact (maxDrawdown_le_iff _ _ _).mpr fun _ _ hij _ => block_interval l hl hg hij
  · have h := (maxDrawdown_le_iff (block l loss gain) day
      (maxDrawdown (block l loss gain) day)).mp le_rfl 0 l (Nat.zero_le l) hd
    rw [prefix_zero, block_prefix, min_self, Nat.sub_self] at h
    simp at h
    linarith only [h]

variable {I : Type*}

/-- Native arbitrary-order certificate: the separator eliminates cross-run
deficits, so no pessimistic sum of two whole droughts is needed. -/
theorem day_test (runs : I → ℕ) {day : ℕ} {loss gain D : ℝ}
    (hd : ∀ a, runs a < day) (hl : 0 ≤ loss) (hg : 0 ≤ gain)
    (hr : ∀ a, (runs a : ℝ) * loss ≤ gain)
    (hD : ∀ a, (runs a : ℝ) * loss ≤ D) :
    DayTest day (fun a => block (runs a) loss gain) D := by
  refine ⟨fun a => end_nonneg (hd a) hg (hr a), ?_, ?_⟩
  · intro a
    rw [block_drawdown (hd a).le hl hg]
    exact hD a
  · intro a b
    obtain ⟨i, hi, ei⟩ := maxPrefix_attained day (block (runs a) loss gain)
    obtain ⟨j, hj, ej⟩ := minPrefix_attained day (block (runs b) loss gain)
    have ha := prefix_le_end (hd a) hi hl hg (hr a)
    have hb := block_interval (runs b) hl hg (i := 0) (j := j) (Nat.zero_le _)
    rw [prefix_zero] at hb
    change maxPrefix day (block (runs a) loss gain) -
      cumEnergy (block (runs a) loss gain) day - minPrefix day (block (runs b) loss gain) ≤ D
    rw [← ei, ← ej]
    linarith only [ha, hb, hD b]

/-- Exact native capacity of a finite concatenation through a longest run.
All later entries of sigma are irrelevant. A bright slot is an explicit reset
hypothesis; the result does not pretend an arbitrary clear hour fully charges. -/
theorem trace_capacity_iff (runs : I → ℕ) (sigma : ℕ → I) {day N M : ℕ}
    (hday : 0 < day) (hd : ∀ a, runs a < day) (hm : ∀ a, runs a ≤ M)
    (hit : ∃ q < N, runs (sigma q) = M) {loss gain reserve capacity : ℝ}
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hr : ∀ a, (runs a : ℝ) * loss ≤ gain) :
    (∃ initial spill state, SpillFeasible (N * day) reserve capacity initial
      (dayTrace day sigma (fun a => block (runs a) loss gain)) spill state) ↔
      reserve + (M : ℝ) * loss ≤ capacity := by
  rw [spill_capacity_iff]
  constructor
  · intro h
    obtain ⟨q, hq, he⟩ := hit
    have hstep : q * day + runs (sigma q) ≤ (q + 1) * day := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (hd (sigma q)).le _
    have hend := hstep.trans (Nat.mul_le_mul_right day (Nat.succ_le_of_lt hq))
    have hb : maxDrawdown (dayTrace day sigma (fun a => block (runs a) loss gain))
        (N * day) ≤ capacity - reserve := by linarith only [h]
    have w := (maxDrawdown_le_iff _ _ _).mp hb (q * day)
      (q * day + runs (sigma q)) (by omega) hend
    rw [dayTrace_prefix hday sigma _ q (hd (sigma q)).le, block_prefix,
      min_self, Nat.sub_self, he] at w
    simp only [Nat.cast_zero, zero_mul, add_zero] at w
    linarith only [w]
  · intro h
    have ht := day_test runs hd hl hg hr (D := (M : ℝ) * loss)
      (fun a => mul_le_mul_of_nonneg_right (by exact_mod_cast hm a) hl)
    have hb : maxDrawdown (dayTrace day sigma (fun a => block (runs a) loss gain))
        (N * day) ≤ (M : ℝ) * loss :=
      (maxDrawdown_le_iff _ _ _).mpr (fun _ _ hij _ => ht.drawdown hday sigma hij)
    linarith only [h, hb]

/-- Equivalently, every allowed block order is feasible exactly at the run bounds. -/
theorem all_orders_iff (runs : I → ℕ) {day : ℕ}
    (hday : 0 < day) (hd : ∀ a, runs a < day) {loss gain reserve capacity : ℝ}
    (hl : 0 ≤ loss) (hg : 0 ≤ gain) (hr : ∀ a, (runs a : ℝ) * loss ≤ gain) :
    AllOrders day reserve capacity
      (fun a k => if k < runs a then loss else 0)
      (fun a k => if k < runs a then 0 else gain) ↔
      ∀ a, reserve + (runs a : ℝ) * loss ≤ capacity := by
  rw [allOrders_iff hday (fun a k _ => by split_ifs <;> positivity)
    (fun a k _ => by split_ifs <;> positivity)]
  have he (a : I) :
      surplus (fun k => if k < runs a then loss else 0)
        (fun k => if k < runs a then 0 else gain) = block (runs a) loss gain := by
    funext k
    by_cases h : k < runs a
    · simp [surplus, block, h]
    · simp [surplus, block, h]
  simp only [he]
  constructor
  · intro h a
    have hb := h.2.1 a
    rw [block_drawdown (hd a).le hl hg] at hb
    linarith only [hb]
  · intro h
    exact day_test runs hd hl hg hr (fun a => by linarith only [h a])

end
end EnergyLib.Storage.DroughtRuns
