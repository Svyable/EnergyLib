-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Dispatch.Foresight.Operate
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Bounds.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.NormNum

/-!
# The exact price of limited foresight

With range `G`, guaranteed rates `p` up and `q` down, and `H` periods of
foresight, the least worst-case miss is `max 0 ((G - (p + q) * (H + 1)) / 2)`.
A matching policy attains it and no policy improves it, even at random.
-/

@[expose] public noncomputable section
namespace EnergyLib.Dispatch.Foresight

open Finset

/-- Least worst-case miss against perfect foresight. -/
def price (G p q : ℝ) (H : ℕ) : ℝ := max 0 ((G - (p + q) * (H + 1)) / 2)

/-- Move a value into `[a, b]`. -/
def squeeze (a b v : ℝ) : ℝ := max a (min b v)

theorem squeeze_step {a b v w d : ℝ} (hd : 0 ≤ d) (h : v ≤ w + d) :
    squeeze a b v ≤ squeeze a b w + d := by
  unfold squeeze
  have h1 := le_max_left a (min b w)
  have h2 := le_max_right a (min b w)
  refine max_le (by linarith) ?_
  rcases min_cases b w with hm | hm <;> rw [hm.1] at h2 ⊢
  · linarith [min_le_left b v]
  · linarith [min_le_right b v]

/-- Aim inside a central strip of the range, then steer. -/
def best (G p q : ℝ) (H : ℕ) : Policy := fun T =>
  let e := price G p q H
  steer (G - e) p H (fun t => squeeze e (G - e) (T.lo t))
    (fun t => squeeze e (G - e) (T.hi t)) T.up T.down

theorem steer_congr (b p : ℝ) (H : ℕ) {lo hi up down lo' hi' up' down' : ℕ → ℝ} (t : ℕ)
    (hb : ∀ s ≤ t + H, lo s = lo' s ∧ hi s = hi' s)
    (hr : ∀ s < t + H, up s = up' s ∧ down s = down' s) :
    steer b p H lo hi up down t = steer b p H lo' hi' up' down' t := by
  have tot : ∀ r k, k ≤ H → r + H ≤ t + H → total up r k = total up' r k := fun r k hk hs =>
    sum_congr rfl fun i hi => (hr _ (by have := mem_range.1 hi; omega)).1
  have rea : ∀ n ≤ t + H, reach hi up n = reach hi' up' n := by
    intro n
    induction n with
    | zero => exact fun h => (hb 0 h).2
    | succ n ih =>
      intro h
      rw [reach, reach, ih (by omega), (hb _ h).2, (hr n (by omega)).1]
  have bar : ∀ s ≤ t, barrier b p H lo hi up s = barrier b p H lo' hi' up' s := fun s hs => by
    unfold barrier
    rw [rea _ (by omega), tot s H le_rfl (by omega)]
    congr 1
    refine sup'_congr _ rfl fun k hk => ?_
    have := mem_range.1 hk
    rw [(hb _ (by omega)).1, tot s k (by omega) (by omega)]
  have key : ∀ s ≤ t, steer b p H lo hi up down s = steer b p H lo' hi' up' down' s := by
    intro s
    induction s with
    | zero => exact bar 0
    | succ s ih =>
      intro h
      rw [steer, steer, ih (by omega), bar _ h, (hr s (by omega)).2]
  exact key t le_rfl

theorem best_foresees (G p q : ℝ) (H : ℕ) : Policy.Foresees (best G p q H) H := by
  intro T S t h
  exact steer_congr _ _ _ t (fun s hs => by rw [(h.1 s hs).1, (h.1 s hs).2]; exact ⟨rfl, rfl⟩) h.2

theorem price_nonneg (G p q : ℝ) (H : ℕ) : 0 ≤ price G p q H := le_max_left _ _

/-- The explicit policy attains the price on every task in the class. -/
theorem best_guarantees {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (H : ℕ) :
    Policy.Guarantees (best G p q H) G p q (price G p q H) := by
  rintro T hT ⟨z, hz, hb⟩
  have he0 := price_nonneg G p q H
  have he1 : (G - (p + q) * (H + 1)) / 2 ≤ price G p q H := le_max_right _ _
  have he2 : 2 * price G p q H ≤ G := by
    have : 0 ≤ (p + q) * ((H : ℝ) + 1) := by positivity
    have : price G p q H ≤ G / 2 := max_le (by linarith) (by linarith)
    linarith
  set e := price G p q H with he
  have mono : ∀ v w : ℝ, v ≤ w → squeeze e (G - e) v ≤ squeeze e (G - e) w := fun v w h => by
    simpa using squeeze_step (a := e) (b := G - e) le_rfl (show v ≤ w + 0 by linarith)
  have low : ∀ v, e ≤ squeeze e (G - e) v := fun v => le_max_left _ _
  have high : ∀ v, squeeze e (G - e) v ≤ G - e := fun v =>
    max_le (by linarith) (min_le_left _ _)
  have hlz : ∀ t, T.lo t ≤ z t := fun t => by linarith [(hb t).1]
  have hzh : ∀ t, z t ≤ T.hi t := fun t => by linarith [(hb t).2]
  let T' : Task := ⟨fun t => squeeze e (G - e) (T.lo t), fun t => squeeze e (G - e) (T.hi t),
    T.up, T.down⟩
  have main := steer_works (T := T') (x := fun t => squeeze e (G - e) (z t)) (a := e)
    (b := G - e) (H := H) hp hq hT.le_up hT.le_down
    (fun t => ⟨squeeze_step (hp.trans (hT.le_up t)) (hz t).1,
      squeeze_step (hq.trans (hT.le_down t)) (hz t).2⟩)
    (fun t => mono _ _ (hlz t)) (fun t => mono _ _ (hzh t)) (fun t => low _) (fun t => high _)
    (by linarith)
  refine ⟨main.1, fun t => ⟨?_, ?_⟩, fun t => ⟨?_, ?_⟩⟩
  · refine le_trans ?_ (main.2 t).1
    have : T.lo t ≤ G := (hlz t).trans ((hzh t).trans (hT.hi_le t))
    exact le_trans (le_min (by linarith) (by linarith)) (le_max_right _ _)
  · refine (main.2 t).2.trans (max_le ?_ ?_)
    · linarith [hT.lo_nonneg t, hlz t, hzh t]
    · exact (min_le_right _ _).trans (by linarith)
  · exact he0.trans ((low _).trans (main.2 t).1)
  · exact ((main.2 t).2.trans (high _)).trans (by linarith)

/-! ### Two futures no policy can tell apart in time -/

/-- Nothing is required until period `H + 1`, which needs full output. -/
def surge (G p q : ℝ) (H : ℕ) : Task :=
  ⟨fun s => if s = H + 1 then G else 0, fun _ => G, fun _ => p, fun _ => q⟩

/-- Nothing is required until period `H + 1`, which needs zero output. -/
def drop (G p q : ℝ) (H : ℕ) : Task :=
  ⟨fun _ => 0, fun s => if s = H + 1 then 0 else G, fun _ => p, fun _ => q⟩

theorem surge_inClass {G : ℝ} (hG : 0 ≤ G) (p q : ℝ) (H : ℕ) : InClass G p q (surge G p q H) :=
  ⟨fun t => by simp only [surge]; split_ifs <;> simp [hG], fun _ => le_rfl, fun _ => le_rfl,
    fun _ => le_rfl⟩

theorem drop_inClass {G : ℝ} (hG : 0 ≤ G) (p q : ℝ) (H : ℕ) : InClass G p q (drop G p q H) :=
  ⟨fun _ => le_rfl, fun t => by simp only [drop]; split_ifs <;> simp [hG], fun _ => le_rfl,
    fun _ => le_rfl⟩

theorem surge_solvable {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (H : ℕ) :
    Solvable (surge G p q H) :=
  ⟨fun _ => G, fun _ => ⟨by simpa [surge] using hp, by simpa [surge] using hq⟩, fun t => by
    simp only [surge]; split_ifs <;> simp [hG]⟩

theorem drop_solvable {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (H : ℕ) :
    Solvable (drop G p q H) :=
  ⟨fun _ => 0, fun _ => ⟨by simpa [drop] using hp, by simpa [drop] using hq⟩, fun t => by
    simp only [drop]; split_ifs <;> simp [hG]⟩

theorem surge_drop_sameView (G p q : ℝ) (H : ℕ) :
    SameView H 0 (surge G p q H) (drop G p q H) :=
  ⟨fun s hs => by simp [surge, drop, show s ≠ H + 1 by omega], fun _ _ => ⟨rfl, rfl⟩⟩

/-- Distance outside the band. -/
def miss (T : Task) (x : ℕ → ℝ) (t : ℕ) : ℝ := max 0 (max (T.lo t - x t) (x t - T.hi t))

/-- **No policy handles both futures.** A finite mixture of policies with `H`
periods of foresight has expected miss at least the price on one of them. -/
theorem two_futures {ι : Type*} [Fintype ι] {G p q : ℝ} (H : ℕ) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (π : ι → Policy) (hπ : ∀ i, (π i).Foresees H)
    (hS : ∀ i, Follows (surge G p q H) (π i (surge G p q H)))
    (hD : ∀ i, Follows (drop G p q H) (π i (drop G p q H))) :
    price G p q H ≤ ∑ i, w i * miss (surge G p q H) (π i (surge G p q H)) (H + 1) ∨
      price G p q H ≤ ∑ i, w i * miss (drop G p q H) (π i (drop G p q H)) (H + 1) := by
  have nn : ∀ T, 0 ≤ ∑ i, w i * miss T (π i T) (H + 1) := fun T =>
    sum_nonneg fun i _ => mul_nonneg (hw i) (le_max_left _ _)
  have tot : ∀ c : ℝ, total (fun _ => c) 0 (H + 1) = ((H : ℝ) + 1) * c := fun c => by
    simp [total]
  have key : G - (p + q) * (H + 1) ≤ ∑ i, w i * miss (surge G p q H) (π i (surge G p q H)) (H + 1)
      + ∑ i, w i * miss (drop G p q H) (π i (drop G p q H)) (H + 1) := by
    have e : G - (p + q) * (H + 1) = ∑ i, w i * (G - (p + q) * (H + 1)) := by
      rw [← Finset.sum_mul, h1, one_mul]
    rw [e, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (hw i)
    have v := hπ i _ _ 0 (surge_drop_sameView G p q H)
    have a := (hS i).rise 0 (H + 1)
    have b := (hD i).fall 0 (H + 1)
    rw [zero_add] at a b
    change _ ≤ _ + total (fun _ => p) 0 (H + 1) at a
    change _ ≤ _ + total (fun _ => q) 0 (H + 1) at b
    rw [tot] at a b
    have m1 : G - π i (surge G p q H) (H + 1) ≤
        miss (surge G p q H) (π i (surge G p q H)) (H + 1) := by
      refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
      simp [surge]
    have m2 : π i (drop G p q H) (H + 1) ≤
        miss (drop G p q H) (π i (drop G p q H)) (H + 1) := by
      refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
      simp [drop]
    linarith
  by_contra! h
  obtain ⟨a, b⟩ := h
  have a0 := nn (surge G p q H)
  rcases max_cases (0 : ℝ) ((G - (p + q) * (H + 1)) / 2) with hm | hm <;>
    rw [price, hm.1] at a b <;> linarith

/-- **Randomizing does not help.** For any finite mixture of policies with `H`
periods of foresight, some solvable task has expected miss at least the price. -/
theorem mixture_miss {ι : Type*} [Fintype ι] {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (H : ℕ) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1) (π : ι → Policy)
    (hπ : ∀ i, (π i).Foresees H)
    (hf : ∀ i T, InClass G p q T → Solvable T → Follows T (π i T)) :
    ∃ T, InClass G p q T ∧ Solvable T ∧
      price G p q H ≤ ∑ i, w i * miss T (π i T) (H + 1) := by
  have cS := surge_inClass hG p q H
  have cD := drop_inClass hG p q H
  have sS := surge_solvable hG hp hq H
  have sD := drop_solvable hG hp hq H
  rcases two_futures H w hw h1 π hπ (fun i => hf i _ cS sS) fun i => hf i _ cD sD with h | h
  · exact ⟨_, cS, sS, h⟩
  · exact ⟨_, cD, sD, h⟩

/-- No single policy beats the price. -/
theorem price_le {G p q e : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) {H : ℕ} (he : 0 ≤ e)
    {π : Policy} (hπ : π.Foresees H) (hg : π.Guarantees G p q e) : price G p q H ≤ e := by
  obtain ⟨T, hT, hs, h⟩ := mixture_miss hG hp hq H (fun _ : Unit => 1) (by simp) (by simp)
    (fun _ => π) (fun _ => hπ) fun _ T a b => (hg T a b).1
  have hb := (hg T hT hs).2.1 (H + 1)
  rw [univ_unique, sum_singleton, one_mul] at h
  exact h.trans (max_le he (max_le (by linarith) (by linarith)))

/-- **Exact price of limited foresight.** This is the value of the game between
the operator and the future, attained by `best`. -/
theorem price_isLeast {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (H : ℕ) :
    IsLeast {e | 0 ≤ e ∧ ∃ π : Policy, π.Foresees H ∧ π.Guarantees G p q e} (price G p q H) :=
  ⟨⟨price_nonneg .., best G p q H, best_foresees G p q H, best_guarantees hG hp hq H⟩,
    fun _ ⟨he, _, h1, h2⟩ => price_le hG hp hq he h1 h2⟩

/-- **Exact forecast horizon.** `H` periods match perfect foresight exactly when
combined up and down movement over `H + 1` periods covers the range. -/
theorem foresight_enough_iff {G p q : ℝ} (hG : 0 ≤ G) (hp : 0 ≤ p) (hq : 0 ≤ q) (H : ℕ) :
    (∃ π : Policy, π.Foresees H ∧ π.Guarantees G p q 0) ↔ G ≤ (p + q) * (H + 1) := by
  constructor
  · rintro ⟨π, h1, h2⟩
    have := (le_max_right _ _).trans (price_le hG hp hq le_rfl h1 h2)
    linarith
  · intro h
    have h0 : price G p q H = 0 := max_eq_left (by linarith)
    exact ⟨best G p q H, best_foresees G p q H, h0 ▸ best_guarantees hG hp hq H⟩

/-- Until the miss reaches zero, one more period is worth exactly half the
combined rate. -/
theorem price_succ {G p q : ℝ} {H : ℕ} (hr : 0 ≤ p + q) (h : (p + q) * (H + 2) ≤ G) :
    price G p q H - price G p q (H + 1) = (p + q) / 2 := by
  rw [price, price, max_eq_right (by linarith), max_eq_right (by push_cast; linarith)]
  push_cast
  ring

end EnergyLib.Dispatch.Foresight
