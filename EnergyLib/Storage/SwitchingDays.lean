/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Storage.DailyRefill

/-!
# Storage when day types can follow one another in any order

A profile gives the demand and refill limit in each period of a day. A day type selects
both jointly. The order can be arbitrary, including a constant sequence. Only the first
`day` entries of each profile matter.

To cover all orders, even allowing a different initial level and a clairvoyant plan for each,
the minimum usable storage for a nonempty finite menu is the larger of two quantities:

* the worst drawdown within one day,
* the worst suffix deficit **plus** the worst prefix deficit, possibly from different days.

This assumes each day can pay for itself. Otherwise no finite capacity works. The full-start
rule that takes as much refill as fits attains the bound for all orders, without forecasts.
The lossless model checks levels at boundaries and allows divisible, optional refill.
-/

@[expose] public section

namespace EnergyLib.Storage

noncomputable section

variable {ι : Type*} {day : ℕ} {reserve capacity D : ℝ}
  {net demand refill : ι → ℕ → ℝ}

/-- Concatenate equal-length profiles in the order `σ`. -/
def dayTrace (day : ℕ) (σ : ℕ → ι) (f : ι → ℕ → ℝ) (k : ℕ) : ℝ :=
  f (σ (k / day)) (k % day)

/-- A separate plan may be chosen after seeing the entire infinite sequence.
Each such plan must meet every finite horizon. -/
def AllOrders (day : ℕ) (reserve capacity : ℝ) (demand refill : ι → ℕ → ℝ) : Prop :=
  ∀ σ : ℕ → ι, ∃ initial added state, ∀ n, Supplies n reserve capacity initial
    (dayTrace day σ demand) (dayTrace day σ refill) added state

/-- Within-day and cross-midnight tests in units of usable storage. -/
def DayTest (day : ℕ) (net : ι → ℕ → ℝ) (D : ℝ) : Prop :=
  (∀ a, 0 ≤ cumEnergy (net a) day) ∧
  (∀ a, maxDrawdown (net a) day ≤ D) ∧
  ∀ a b, maxPrefix day (net a) - cumEnergy (net a) day - minPrefix day (net b) ≤ D

/-- The cumulative net change inside one day separates at its first boundary. -/
theorem dayTrace_prefix (hday : 0 < day) (σ : ℕ → ι) (net : ι → ℕ → ℝ) (q : ℕ)
    {i : ℕ} (hi : i ≤ day) :
    cumEnergy (dayTrace day σ net) (q * day + i) =
      cumEnergy (dayTrace day σ net) (q * day) + cumEnergy (net (σ q)) i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : i < day := hi
    have he : dayTrace day σ net (q * day + i) = net (σ q) i := by
      unfold dayTrace
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hday, Nat.div_eq_of_lt h, Nat.zero_add,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h]
    rw [← Nat.add_assoc, prefix_succ, ih (by omega), he, prefix_succ, add_assoc]

/-- Removing a complete intervening day cannot decrease a deficit. -/
theorem DayTest.boundary_mono (h : DayTest day net D) (hday : 0 < day) (σ : ℕ → ι) :
    Monotone (fun q => cumEnergy (dayTrace day σ net) (q * day)) := by
  apply monotone_nat_of_le_succ
  intro q
  rw [Nat.succ_mul, dayTrace_prefix hday σ net q le_rfl]
  exact le_add_of_nonneg_right (h.1 _)

/-- A run lies inside one day or is bounded by a suffix and a prefix. -/
theorem DayTest.drawdown (h : DayTest day net D) (hday : 0 < day) (σ : ℕ → ι)
    {i j : ℕ} (hij : i ≤ j) :
    cumEnergy (dayTrace day σ net) i - cumEnergy (dayTrace day σ net) j ≤ D := by
  have decomp (k : ℕ) : k / day * day + k % day = k := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  have splitAt (k : ℕ) : cumEnergy (dayTrace day σ net) k =
      cumEnergy (dayTrace day σ net) (k / day * day) +
        cumEnergy (net (σ (k / day))) (k % day) := by
    simpa only [decomp] using dayTrace_prefix hday σ net (k / day) (Nat.mod_lt k hday).le
  rw [splitAt i, splitAt j]
  rcases (Nat.div_le_div_right hij (c := day)).eq_or_lt with e | lt
  · rw [e, add_sub_add_left_eq_sub]
    have hi := decomp i
    rw [e] at hi
    have hj := decomp j
    exact (maxDrawdown_le_iff _ _ _).mp (h.2.1 _) _ _ (by omega) (Nat.mod_lt j hday).le
  · have mid := h.boundary_mono hday σ (show i / day + 1 ≤ j / day from lt)
    dsimp only at mid
    rw [Nat.succ_mul, dayTrace_prefix hday σ net _ le_rfl] at mid
    have hi := (prefix_mem_interval (net (σ (i / day))) (Nat.mod_lt i hday).le).2
    have hj := (prefix_mem_interval (net (σ (j / day))) (Nat.mod_lt j hday).le).1
    linarith only [hi, hj, mid, h.2.2 (σ (i / day)) (σ (j / day))]

/-- One full-start policy suffices. The decision at each period uses the available refill,
the current draw and the current level, with no later observations. -/
theorem DayTest.fullest (hday : 0 < day)
    (hd : ∀ a i, i < day → 0 ≤ demand a i) (hr : ∀ a i, i < day → 0 ≤ refill a i)
    (h : DayTest day (fun a => surplus (demand a) (refill a)) (capacity - reserve))
    (σ : ℕ → ι) (n : ℕ) :
    Supplies n reserve capacity capacity (dayTrace day σ demand) (dayTrace day σ refill)
      (fullestRefill (dayTrace day σ demand) (dayTrace day σ refill))
      (spillState (dayTrace day σ (fun a => surplus (demand a) (refill a))) capacity 0) :=
  fullest_supplies (fun k _ => hd _ _ (Nat.mod_lt k hday))
    (fun k _ => hr _ _ (Nat.mod_lt k hday)) (fun _ _ hij _ => h.drawdown hday σ hij)

/-- The attaining action uses only the measured level, current demand, refill limit and
capacity. This identity holds without any balance or periodicity hypothesis. -/
theorem fullestRefill_feedback (d r : ℕ → ℝ) (C : ℝ) (k : ℕ) :
    fullestRefill d r k = min (r k) (C - spillState (surplus d r) C 0 k + d k) := by
  have eq := (spillState_succ (surplus d r) C 0 k).symm.trans
    (spillState_clip (surplus d r) C 0 k)
  have he : surplus d r k = r k - d k := rfl
  rw [he] at eq
  unfold fullestRefill
  rcases le_total (r k) (C - spillState (surplus d r) C 0 k + d k) with h | h
  · rw [min_eq_left h]
    rw [min_eq_right (show spillState (surplus d r) C 0 k + (r k - d k) ≤ C
      by linarith only [h])] at eq
    linarith only [eq]
  · rw [min_eq_right h]
    rw [min_eq_left (show C ≤ spillState (surplus d r) C 0 k + (r k - d k)
      by linarith only [h])] at eq
    linarith only [eq]

/-- **Arbitrary ordering criterion.** Necessity uses just constant orders and a single
transition between any chosen pair. Sufficiency uses the same refill rule in all cases. -/
theorem allOrders_iff (hday : 0 < day)
    (hd : ∀ a i, i < day → 0 ≤ demand a i) (hr : ∀ a i, i < day → 0 ≤ refill a i) :
    AllOrders day reserve capacity demand refill ↔
      DayTest day (fun a => surplus (demand a) (refill a)) (capacity - reserve) := by
  let f := fun a => surplus (demand a) (refill a)
  constructor
  · intro h
    have bound (σ : ℕ → ι) {i j : ℕ} (hij : i ≤ j) :
        cumEnergy (dayTrace day σ f) i - cumEnergy (dayTrace day σ f) j ≤
          capacity - reserve := by
      obtain ⟨_, _, _, hp⟩ := h σ
      exact (hp j).drawdown_le hij le_rfl
    have first (σ : ℕ → ι) {i : ℕ} (hi : i ≤ day) :
        cumEnergy (dayTrace day σ f) i = cumEnergy (f (σ 0)) i := by
      simpa using dayTrace_prefix hday σ f 0 hi
    change DayTest day f (capacity - reserve)
    refine ⟨fun a => ?_, fun a => ?_, fun a b => ?_⟩
    · let σ : ℕ → ι := fun _ => a
      have hp (g : ι → ℕ → ℝ) (k : ℕ) :
          dayTrace day σ g (k + day) = dayTrace day σ g k := by
        simp [dayTrace, σ]
      have bal : 0 ≤ cumEnergy (dayTrace day σ f) day :=
        ((supplies_forever_iff hday (hp demand) (hp refill)
          (fun k => hd _ _ (Nat.mod_lt k hday))
          (fun k => hr _ _ (Nat.mod_lt k hday))).mp (h σ)).1
      rw [first σ le_rfl] at bal
      exact bal
    · rw [maxDrawdown_le_iff]
      intro i j hij hj
      have w := bound (fun _ => a) hij
      rw [first _ (hij.trans hj), first _ hj] at w
      exact w
    · obtain ⟨i, hi, ei⟩ := maxPrefix_attained day (f a)
      obtain ⟨j, hj, ej⟩ := minPrefix_attained day (f b)
      let σ : ℕ → ι := fun k => if k = 0 then a else b
      have w := bound σ (show i ≤ day + j by omega)
      have endDay : cumEnergy (dayTrace day σ f) (day + j) =
          cumEnergy (dayTrace day σ f) day + cumEnergy (f b) j := by
        simpa only [one_mul, show σ 1 = b by simp [σ]] using dayTrace_prefix hday σ f 1 hj
      rw [first σ hi, endDay, first σ le_rfl, show σ 0 = a from rfl, ei, ej] at w
      linarith only [w]
  · intro h σ
    exact ⟨_, _, _, h.fullest hday hd hr σ⟩

/-- **Price of switching.** Twice the usable storage needed for every day separately
always suffices for arbitrary switches. It is enough to check single-day drawdowns
and balance, even without testing each type against itself across midnight. -/
theorem allOrders_double (hday : 0 < day)
    (hd : ∀ a i, i < day → 0 ≤ demand a i) (hr : ∀ a i, i < day → 0 ≤ refill a i)
    (hbal : ∀ a, 0 ≤ cumEnergy (surplus (demand a) (refill a)) day)
    (hfit : ∀ a, maxDrawdown (surplus (demand a) (refill a)) day ≤ D) :
    AllOrders day reserve (reserve + 2 * D) demand refill := by
  rw [allOrders_iff hday hd hr]
  let f := fun a => surplus (demand a) (refill a)
  have run (a : ι) : ∀ i j, i ≤ j → j ≤ day → cumEnergy (f a) i - cumEnergy (f a) j ≤ D :=
    (maxDrawdown_le_iff _ _ _).mp (hfit a)
  change DayTest day f _
  refine ⟨hbal, fun a => ?_, fun a b => ?_⟩
  · have w : maxDrawdown (f a) day ≤ D := hfit a
    linarith only [w, run a day day le_rfl le_rfl]
  · obtain ⟨i, hi, ei⟩ := maxPrefix_attained day (f a)
    obtain ⟨j, hj, ej⟩ := minPrefix_attained day (f b)
    have h := run b 0 j (Nat.zero_le j) hj
    rw [prefix_zero] at h
    linarith only [ei, ej, h, run a i day hi le_rfl]

section Finite

variable [Fintype ι] [Nonempty ι]

/-- Only three maxima over the menu are needed. No ordered pairs are enumerated. -/
def switchingDrawdown (day : ℕ) (net : ι → ℕ → ℝ) : ℝ :=
  max (Finset.univ.sup' Finset.univ_nonempty (fun a => maxDrawdown (net a) day))
    (Finset.univ.sup' Finset.univ_nonempty
        (fun a => maxPrefix day (net a) - cumEnergy (net a) day) +
      Finset.univ.sup' Finset.univ_nonempty (fun b => -minPrefix day (net b)))

/-- The worst suffix and worst prefix may be chosen independently. -/
theorem dayTest_iff (day : ℕ) (net : ι → ℕ → ℝ) (D : ℝ) :
    DayTest day net D ↔
      (∀ a, 0 ≤ cumEnergy (net a) day) ∧ switchingDrawdown day net ≤ D := by
  unfold DayTest switchingDrawdown
  rw [max_le_iff, Finset.sup'_le_iff]
  simp only [Finset.mem_univ, forall_const]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  let s := fun a => maxPrefix day (net a) + -cumEnergy (net a) day
  let p := fun b => -minPrefix day (net b)
  simp only [sub_eq_add_neg]
  change (∀ a b, s a + p b ≤ D) ↔
    Finset.univ.sup' Finset.univ_nonempty s + Finset.univ.sup' Finset.univ_nonempty p ≤ D
  constructor
  · intro h
    obtain ⟨a, _, ea⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty s
    obtain ⟨b, _, eb⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
    rw [ea, eb]
    exact h a b
  · intro h a b
    exact (add_le_add (Finset.le_sup' s (Finset.mem_univ a))
      (Finset.le_sup' p (Finset.mem_univ b))).trans h

/-- The exact minimum for a finite menu, including attainment at equality. -/
theorem allOrders_capacity_iff (hday : 0 < day)
    (hd : ∀ a i, i < day → 0 ≤ demand a i) (hr : ∀ a i, i < day → 0 ≤ refill a i) :
    AllOrders day reserve capacity demand refill ↔
      (∀ a, 0 ≤ cumEnergy (surplus (demand a) (refill a)) day) ∧
        reserve + switchingDrawdown day (fun a => surplus (demand a) (refill a)) ≤ capacity := by
  rw [allOrders_iff hday hd hr, dayTest_iff, le_sub_iff_add_le']

end Finite

/-- Two types of two-period day. Both offer two units, one early and the other late. -/
def splitRefill (a : Bool) (k : ℕ) : ℝ :=
  if k % 2 = (if a then 0 else 1) then 2 else 0

/-- **Sharp factor two.** Each profile repeated on its own needs exactly one unit.
The transition from early to late forces two consecutive periods with no refill. -/
theorem switching_sharp (C : ℝ) :
    (∀ a : Bool, (∃ initial added state, ∀ n,
        Supplies n 0 C initial steadyDemand (splitRefill a) added state) ↔ 1 ≤ C) ∧
    (AllOrders 2 0 C (fun _ => steadyDemand) splitRefill ↔ 2 ≤ C) := by
  have hd : ∀ k, 0 ≤ steadyDemand k := by intro k; norm_num [steadyDemand]
  have hr (a : Bool) (k : ℕ) : 0 ≤ splitRefill a k := by
    unfold splitRefill
    split_ifs <;> norm_num
  have hb (a : Bool) : 0 ≤ cumEnergy (surplus steadyDemand (splitRefill a)) 2 := by
    cases a <;> norm_num [cumEnergy, surplus, steadyDemand, splitRefill, Finset.sum_range_succ]
  constructor
  · intro a
    rw [supplies_forever_iff (day := 2) (by norm_num) (fun _ => rfl)
      (fun k => by simp [splitRefill]) hd (hr a), and_iff_right (hb a)]
    cases a <;> norm_num [maxDrawdown, runningHigh, cumEnergy, surplus, steadyDemand, splitRefill,
      Finset.sum_range_succ]
  · constructor
    · intro h
      obtain ⟨_, _, _, hp⟩ := h (fun k => decide (k = 0))
      have w := (hp 3).drawdown_le (show 1 ≤ 3 by norm_num) le_rfl
      norm_num [cumEnergy, surplus, dayTrace, steadyDemand, splitRefill, Finset.sum_range_succ] at w
      exact w
    · intro h
      have hw (a : Bool) : maxDrawdown (surplus steadyDemand (splitRefill a)) 2 ≤ C / 2 := by
        have he : maxDrawdown (surplus steadyDemand (splitRefill a)) 2 = 1 := by
          cases a <;> norm_num [maxDrawdown, runningHigh, cumEnergy, surplus, steadyDemand,
            splitRefill, Finset.sum_range_succ]
        linarith
      have he := allOrders_double (reserve := 0) (demand := fun _ => steadyDemand)
        (refill := splitRefill) (day := 2) (by norm_num) (fun _ k _ => hd k)
        (fun a k _ => hr a k) hb hw
      rwa [show (0 : ℝ) + 2 * (C / 2) = C by ring] at he

end

end EnergyLib.Storage
