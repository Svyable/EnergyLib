-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Dispatch.Foresight.Basic

/-!
# An optimal policy with limited foresight

The policy keeps two moving barriers. The lower barrier covers every visible
requirement, and the highest requirement that could still appear just beyond
view. The upper barrier is its mirror image. The barriers never cross when
`(p + q) * (H + 1)` covers the range of the band.
-/

@[expose] public noncomputable section
namespace EnergyLib.Dispatch.Foresight

open Finset

/-- Highest value any admissible path could have reached by now. -/
def reach (hi up : ℕ → ℝ) : ℕ → ℝ
  | 0 => hi 0
  | t + 1 => min (hi (t + 1)) (reach hi up t + up t)

/-- Least safe value: covers visible requirements and the worst unseen one. -/
def barrier (b p : ℝ) (H : ℕ) (lo hi up : ℕ → ℝ) (t : ℕ) : ℝ :=
  max ((range (H + 1)).sup' nonempty_range_add_one fun k => lo (t + k) - total up t k)
    (min b (reach hi up (t + H) + p) - total up t H - p)

theorem reach_le (hi up : ℕ → ℝ) (t k : ℕ) :
    reach hi up (t + k) ≤ hi t + total up t k := by
  induction k with
  | zero => cases t <;> simp [reach, total_zero]
  | succ k ih =>
    rw [total_succ, ← add_assoc, reach]
    have := min_le_right (hi (t + k + 1)) (reach hi up (t + k) + up (t + k))
    linarith

theorem le_reach {hi up x : ℕ → ℝ} (h : ∀ t, x t ≤ hi t)
    (hs : ∀ t, x (t + 1) ≤ x t + up t) (t : ℕ) : x t ≤ reach hi up t := by
  induction t with
  | zero => exact h 0
  | succ t ih => exact le_min (h _) ((hs t).trans (by linarith))

theorem lo_le_barrier (b p : ℝ) (H : ℕ) (lo hi up : ℕ → ℝ) (t : ℕ) :
    lo t ≤ barrier b p H lo hi up t := by
  refine le_trans ?_ (le_max_left _ _)
  have := le_sup' (fun k => lo (t + k) - total up t k) (mem_range.2 (Nat.succ_pos H))
  rwa [add_zero, total_zero, sub_zero] at this

/-- The lower barrier never climbs faster than the path can. -/
theorem barrier_step {b p : ℝ} {H : ℕ} {lo hi up x : ℕ → ℝ} (hp : 0 ≤ p)
    (hup : ∀ t, p ≤ up t) (hb : ∀ t, x t ≤ b) (hl : ∀ t, lo t ≤ x t)
    (hh : ∀ t, x t ≤ hi t) (hs : ∀ t, x (t + 1) ≤ x t + up t) (t : ℕ) :
    barrier b p H lo hi up (t + 1) ≤ barrier b p H lo hi up t + up t := by
  have hB : min b (reach hi up (t + H) + p) - total up t H - p ≤ barrier b p H lo hi up t :=
    le_max_right _ _
  have h1 := total_succ up t H
  have h2 := total_succ' up t H
  have hN := hup (t + H)
  refine max_le (sup'_le _ _ fun k hk => ?_) ?_
  · rcases Nat.lt_or_ge k H with h | h
    · have hA := (le_sup' (fun k => lo (t + k) - total up t k)
        (mem_range.2 (Nat.succ_lt_succ h))).trans
          (le_max_left _ (min b (reach hi up (t + H) + p) - total up t H - p))
      change _ ≤ barrier b p H lo hi up t at hA
      have h3 := total_succ' up t k
      have h4 : t + 1 + k = t + (k + 1) := by omega
      rw [h4]
      linarith
    · obtain rfl : k = H := by have := mem_range.1 hk; omega
      have hr := le_reach hh hs (t + k)
      have hz := hs (t + k)
      have hl' := hl (t + k + 1)
      have hb' := hb (t + k + 1)
      have h4 : t + 1 + k = t + k + 1 := by omega
      rw [h4]
      rcases min_cases b (reach hi up (t + k) + p) with h | h <;> rw [h.1] at hB <;> linarith
  · have h4 : t + 1 + H = t + H + 1 := by omega
    have hr : reach hi up (t + H + 1) ≤ reach hi up (t + H) + up (t + H) := min_le_right _ _
    have m1 := min_le_left b (reach hi up (t + H + 1) + p)
    have m2 := min_le_right b (reach hi up (t + H + 1) + p)
    rw [h4]
    rcases min_cases b (reach hi up (t + H) + p) with h | h <;> rw [h.1] at hB <;> linarith

/-- A visible requirement never conflicts with the mirrored unseen one. -/
theorem visible_unseen {a q : ℝ} {H k : ℕ} {lo up down : ℕ → ℝ} (t : ℕ) (hk : k ≤ H)
    (hu : 0 ≤ total up t k) (hd : 0 ≤ total down t k) :
    lo (t + k) - total up t k +
      (min a (reach (-lo) down (t + H) + q) - total down t H - q) ≤ 0 := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h1 := reach_le (-lo) down (t + k) j
  have h2 := total_add down t k j
  have h3 := min_le_right a (reach (-lo) down (t + (k + j)) + q)
  rw [Pi.neg_apply, add_assoc] at h1
  linarith

/-- The two barriers leave room for the path. -/
theorem barriers_ordered {a b p q : ℝ} {H : ℕ} {lo hi up down x : ℕ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hup : ∀ t, p ≤ up t) (hdown : ∀ t, q ≤ down t)
    (hl : ∀ t, lo t ≤ x t) (hh : ∀ t, x t ≤ hi t)
    (rise : ∀ t k, x (t + k) ≤ x t + total up t k)
    (fall : ∀ t k, x t ≤ x (t + k) + total down t k)
    (hab : b - a ≤ (p + q) * (H + 1)) (t : ℕ) :
    barrier b p H lo hi up t + barrier (-a) q H (-hi) (-lo) down t ≤ 0 := by
  have pu : ∀ k, 0 ≤ total up t k := fun k =>
    (mul_nonneg k.cast_nonneg hp).trans (mul_le_total hup t k)
  have pd : ∀ k, 0 ≤ total down t k := fun k =>
    (mul_nonneg k.cast_nonneg hq).trans (mul_le_total hdown t k)
  rw [← le_neg_iff_add_nonpos_right]
  refine max_le (sup'_le _ _ fun k hk => ?_) ?_ <;>
    rw [le_neg, barrier] <;> refine max_le (sup'_le _ _ fun j hj => ?_) ?_
  · have h1 := rise t k
    have h2 := fall t j
    have h3 := hl (t + k)
    have h4 := hh (t + j)
    rw [Pi.neg_apply]
    linarith
  · have := visible_unseen (a := -a) (q := q) (lo := lo) t
      (Nat.lt_succ_iff.1 (mem_range.1 hk)) (pu k) (pd k)
    linarith
  · have := visible_unseen (a := b) (q := p) (lo := -hi) (up := down) (down := up) t
      (Nat.lt_succ_iff.1 (mem_range.1 hj)) (pd j) (pu j)
    rw [neg_neg] at this
    linarith
  · have h1 := min_le_left b (reach hi up (t + H) + p)
    have h2 := min_le_left (-a) (reach (-lo) down (t + H) + q)
    have h3 := mul_le_total hup t H
    have h4 := mul_le_total hdown t H
    nlinarith

/-- Drift down as far as allowed, but never below the lower barrier. -/
def steer (b p : ℝ) (H : ℕ) (lo hi up down : ℕ → ℝ) : ℕ → ℝ
  | 0 => barrier b p H lo hi up 0
  | t + 1 => max (steer b p H lo hi up down t - down t) (barrier b p H lo hi up (t + 1))

/-- The steered path satisfies every limit and every band. -/
theorem steer_works {a b p q : ℝ} {H : ℕ} {T : Task} {x : ℕ → ℝ}
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hup : ∀ t, p ≤ T.up t) (hdown : ∀ t, q ≤ T.down t)
    (hx : Follows T x) (hl : ∀ t, T.lo t ≤ x t) (hh : ∀ t, x t ≤ T.hi t)
    (ha : ∀ t, a ≤ x t) (hb : ∀ t, x t ≤ b) (hab : b - a ≤ (p + q) * (H + 1)) :
    Follows T (steer b p H T.lo T.hi T.up T.down) ∧
      ∀ t, T.lo t ≤ steer b p H T.lo T.hi T.up T.down t ∧
        steer b p H T.lo T.hi T.up T.down t ≤ T.hi t := by
  set y := steer b p H T.lo T.hi T.up T.down with hy
  set L := barrier b p H T.lo T.hi T.up
  set R := barrier (-a) q H (-T.hi) (-T.lo) T.down with hR
  have LR : ∀ t, L t + R t ≤ 0 :=
    barriers_ordered hp hq hup hdown hl hh hx.rise hx.fall hab
  have Ls : ∀ t, L (t + 1) ≤ L t + T.up t :=
    barrier_step hp hup hb hl hh fun t => (hx t).1
  have Rs : ∀ t, R (t + 1) ≤ R t + T.down t :=
    barrier_step (x := -x) hq hdown (fun t => neg_le_neg (ha t)) (fun t => neg_le_neg (hh t))
      (fun t => neg_le_neg (hl t)) fun t => by
        have := (hx t).2
        simp only [Pi.neg_apply]
        linarith
  have yL : ∀ t, L t ≤ y t := fun t => by
    cases t with
    | zero => exact le_rfl
    | succ t => exact le_max_right _ _
  have yR : ∀ t, y t ≤ -R t := fun t => by
    induction t with
    | zero => have := LR 0; change L 0 ≤ _; linarith
    | succ t ih => exact max_le (by linarith [Rs t]) (by linarith [LR (t + 1)])
  refine ⟨fun t => ⟨max_le ?_ ?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · linarith [hup t, hdown t]
  · linarith [Ls t, yL t]
  · have : y t - T.down t ≤ y (t + 1) := le_max_left _ _
    linarith
  · exact (lo_le_barrier ..).trans (yL t)
  · have : -T.hi t ≤ R t := lo_le_barrier (-a) q H (-T.hi) (-T.lo) T.down t
    linarith [yR t]

end EnergyLib.Dispatch.Foresight
