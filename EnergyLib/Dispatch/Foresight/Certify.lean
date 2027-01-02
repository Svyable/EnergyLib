-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Dispatch.Foresight.Price
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Checking a task is harder than operating it

Testing rolling windows of `W` steps certifies a whole task exactly when the
slower of the two rates can cross the range in `W + 1` steps. If one rate can
be zero, no window length certifies, though finite foresight still operates.
-/

@[expose] public noncomputable section
namespace EnergyLib.Dispatch.Foresight

/-- The task can be met on the periods `a, …, a + W` taken alone. -/
def WindowSolvable (T : Task) (a W : ℕ) : Prop :=
  ∃ x : ℕ → ℝ,
    (∀ t, a ≤ t → t < a + W → x (t + 1) ≤ x t + T.up t ∧ x t ≤ x (t + 1) + T.down t) ∧
    ∀ t, a ≤ t → t ≤ a + W → T.lo t ≤ x t ∧ x t ≤ T.hi t

/-- No requirement is out of reach of another `k ≤ W` steps away. -/
def GapsClosed (T : Task) (t k : ℕ) : Prop :=
  T.lo (t + k) ≤ T.hi t + total T.up t k ∧ T.lo t ≤ T.hi (t + k) + total T.down t k

theorem WindowSolvable.gaps {T : Task} {a W k : ℕ} (h : WindowSolvable T a W) (hk : k ≤ W) :
    GapsClosed T a k := by
  obtain ⟨x, hs, hb⟩ := h
  have key : ∀ j ≤ k, x (a + j) ≤ x a + total T.up a j ∧ x a ≤ x (a + j) + total T.down a j := by
    intro j
    induction j with
    | zero => simp [total_zero]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 := hs (a + j) (by omega) (by omega)
      rw [total_succ, total_succ, ← add_assoc]
      constructor <;> linarith
  have h1 := key k le_rfl
  have h2 := hb a le_rfl (by omega)
  have h3 := hb (a + k) (by omega) (by omega)
  constructor <;> linarith

/-- Allowed change between two times, in the direction of travel. -/
def travel (T : Task) (s t : ℕ) : ℝ :=
  if s ≤ t then total T.up s (t - s) else total T.down t (s - t)

/-- Least value at `t` forced by the requirement at `s`. -/
def forced (T : Task) (t s : ℕ) : ℝ :=
  if t ≤ s then T.lo s - total T.up t (s - t) else T.lo s - total T.down s (t - s)

/-- **Infinite-horizon gap test.** A bounded task is solvable forever exactly
when every pair of periods is compatible. -/
theorem solvable_iff_gaps {T : Task} (hu : ∀ t, 0 ≤ T.up t) (hd : ∀ t, 0 ≤ T.down t) :
    Solvable T ↔ ∀ t k, GapsClosed T t k := by
  constructor
  · rintro ⟨x, hx, hb⟩ t k
    have h1 := hx.rise t k
    have h2 := hx.fall t k
    have h3 := hb t
    have h4 := hb (t + k)
    constructor <;> linarith
  · intro h
    have le_hi : ∀ t s, forced T t s ≤ T.hi t := fun t s => by
      unfold forced
      split_ifs with hs
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
        rw [Nat.add_sub_cancel_left]
        linarith [(h t k).1]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_le.1 hs).le
        rw [Nat.add_sub_cancel_left]
        linarith [(h s k).2]
    have bdd : ∀ t, BddAbove (Set.range (forced T t)) := fun t =>
      ⟨T.hi t, by rintro _ ⟨s, rfl⟩; exact le_hi t s⟩
    have up_step : ∀ t s, forced T (t + 1) s ≤ forced T t s + T.up t := fun t s => by
      unfold forced
      rcases Nat.lt_or_ge t s with hs | hs
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hs)
        rw [ite_eq_left (by omega), ite_eq_left (by omega), show t.succ + k - (t + 1) = k by omega,
          show t.succ + k - t = k + 1 by omega, total_succ']
        linarith
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
        rw [ite_eq_right (by omega), show s + k + 1 - s = k + 1 by omega, total_succ]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [add_zero, le_refl, ite_true, Nat.sub_self, total_zero]
          linarith [hu s, hd s]
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
          linarith [hu (s + k), hd (s + k)]
    have down_step : ∀ t s, forced T t s ≤ forced T (t + 1) s + T.down t := fun t s => by
      unfold forced
      rcases Nat.lt_or_ge t s with hs | hs
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hs)
        rw [ite_eq_left (by omega), ite_eq_left (by omega), show t.succ + k - (t + 1) = k by omega,
          show t.succ + k - t = k + 1 by omega, total_succ']
        linarith [hu t, hd t]
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
        rw [ite_eq_right (show ¬ s + k + 1 ≤ s by omega), show s + k + 1 - s = k + 1 by omega,
          total_succ]
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp only [add_zero, le_refl, ite_true, Nat.sub_self, total_zero]
          linarith
        · rw [ite_eq_right (by omega), Nat.add_sub_cancel_left]
          linarith
    refine ⟨fun t => ⨆ s, forced T t s, fun t => ⟨ciSup_le fun s => ?_, ciSup_le fun s => ?_⟩,
      fun t => ⟨?_, ?_⟩⟩
    · linarith [up_step t s, le_ciSup (bdd t) s]
    · linarith [down_step t s, le_ciSup (bdd (t + 1)) s]
    · have := le_ciSup (bdd t) t
      simp only [forced, le_refl, ite_true, Nat.sub_self, total_zero] at this
      linarith
    · have : ⨆ s, forced T t s ≤ T.hi t := ciSup_le (le_hi t)
      linarith

/-- Full range needed at time `0`, none at `W + 1`, and the reverse. -/
def climb (G p q : ℝ) (W : ℕ) : Task :=
  ⟨fun s => if s = W + 1 then G else 0, fun s => if s = 0 then 0 else G, fun _ => p, fun _ => q⟩

def descent (G p q : ℝ) (W : ℕ) : Task :=
  ⟨fun s => if s = 0 then G else 0, fun s => if s = W + 1 then 0 else G, fun _ => p, fun _ => q⟩

/-- **Exact certification window.** Passing every window of `W` steps proves the
whole task solvable exactly when each rate alone covers the range in `W + 1`. -/
theorem windows_certify_iff {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (W : ℕ) :
    (∀ T, InClass G p q T → (∀ a, WindowSolvable T a W) → Solvable T) ↔
      G ≤ p * (W + 1) ∧ G ≤ q * (W + 1) := by
  have tot : ∀ c : ℝ, total (fun _ => c) 0 (W + 1) = ((W : ℝ) + 1) * c := fun c => by
    simp [total]
  constructor
  · intro h
    constructor
    · have hs := h (climb G p q W)
        ⟨fun t => by simp only [climb]; split_ifs <;> simp [hG],
          fun t => by simp only [climb]; split_ifs <;> simp [hG], fun _ => le_rfl,
          fun _ => le_rfl⟩ fun a => by
            by_cases ha : a = 0
            · refine ⟨fun _ => 0, fun _ _ _ => by simp [climb, hp, hq], fun t _ ht => ?_⟩
              simp only [climb]
              rw [ite_eq_right (by omega)]
              split_ifs <;> simp [hG]
            · refine ⟨fun _ => G, fun _ _ _ => by simp [climb, hp, hq], fun t ht _ => ?_⟩
              simp only [climb]
              rw [ite_eq_right (show t ≠ 0 by omega)]
              split_ifs <;> simp [hG]
      have := ((solvable_iff_gaps (fun _ => hp) fun _ => hq).1 hs 0 (W + 1)).1
      change _ ≤ _ + total (fun _ => p) 0 (W + 1) at this
      rw [tot] at this
      simp [climb] at this
      linarith
    · have hs := h (descent G p q W)
        ⟨fun t => by simp only [descent]; split_ifs <;> simp [hG],
          fun t => by simp only [descent]; split_ifs <;> simp [hG], fun _ => le_rfl,
          fun _ => le_rfl⟩ fun a => by
            by_cases ha : a = 0
            · refine ⟨fun _ => G, fun _ _ _ => by simp [descent, hp, hq], fun t _ ht => ?_⟩
              simp only [descent]
              rw [ite_eq_right (show t ≠ W + 1 by omega)]
              split_ifs <;> simp [hG]
            · refine ⟨fun _ => 0, fun _ _ _ => by simp [descent, hp, hq], fun t ht _ => ?_⟩
              simp only [descent]
              rw [ite_eq_right (show t ≠ 0 by omega)]
              split_ifs <;> simp [hG]
      have := ((solvable_iff_gaps (fun _ => hp) fun _ => hq).1 hs 0 (W + 1)).2
      change _ ≤ _ + total (fun _ => q) 0 (W + 1) at this
      rw [tot] at this
      simp [descent] at this
      linarith
  · rintro ⟨h1, h2⟩ T hT hw
    rw [solvable_iff_gaps (fun t => hp.trans (hT.le_up t)) fun t => hq.trans (hT.le_down t)]
    intro t k
    rcases Nat.lt_or_ge W k with hk | hk
    · have hk' : (W : ℝ) + 1 ≤ k := by exact_mod_cast hk
      have a := mul_le_total hT.le_up t k
      have b := mul_le_total hT.le_down t k
      have c1 := mul_le_mul_of_nonneg_left hk' hp
      have c2 := mul_le_mul_of_nonneg_left hk' hq
      have lohi : ∀ s, T.lo s ≤ T.hi s := fun s => by
        obtain ⟨x, -, hb⟩ := hw s
        exact (hb s le_rfl (by omega)).1.trans (hb s le_rfl (by omega)).2
      constructor
      · linarith [lohi (t + k), hT.hi_le (t + k), hT.lo_nonneg t, lohi t]
      · linarith [lohi t, hT.hi_le t, hT.lo_nonneg (t + k), lohi (t + k)]
    · exact (hw t).gaps hk

/-- **Operable but not certifiable.** If the quantity may be unable to rise, no
rolling window proves a task solvable. Foresight of `G / q` periods still
matches perfect foresight on every solvable task. -/
theorem operable_not_certifiable {G q : ℝ} (hG : 0 < G) (hq : 0 < q) :
    (∀ W, ∃ T, InClass G 0 q T ∧ (∀ a, WindowSolvable T a W) ∧ ¬ Solvable T) ∧
      ∃ H, ∃ π : Policy, π.Foresees H ∧ π.Guarantees G 0 q 0 := by
  constructor
  · intro W
    by_contra! h
    have := ((windows_certify_iff hG.le le_rfl hq.le W).1 h).1
    linarith
  · obtain ⟨H, hH⟩ := exists_nat_ge (G / q)
    refine ⟨H, (foresight_enough_iff hG.le le_rfl hq.le H).2 ?_⟩
    rw [div_le_iff₀ hq] at hH
    linarith

end EnergyLib.Dispatch.Foresight
