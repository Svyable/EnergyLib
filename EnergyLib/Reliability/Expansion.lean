-- SPDX-License-Identifier: 0BSD
module

public import EnergyLib.Reliability.Regional

/-!
# Continuous expansion under multi-hour contingency paths

One set of line ratings, symmetric battery power and energy additions is
chosen before the path. Flows and actual charging may depend on the path.
Existing lines, batteries and initial stock are retained. Added energy
capacity starts empty. The box also specifies physical flow ceilings.
-/
@[expose] public noncomputable section
namespace EnergyLib.Expansion
open EnergyLib.Recharge EnergyLib.Regional EnergyLib.Foundations.Transmission

abbrev Build (n : ℕ) := (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → Fin n → ℝ)
abbrev Design (n m : ℕ) := (ℝ × Build n) × Routing n m

variable {n m : ℕ}

structure Study (n m : ℕ) where
  grid : Grid n m
  request : Fin m → Fin n → ℕ → ℝ
  availability : Routing n m
  upper : Design n m
  price : Build n
  decay : ∀ s i t, (grid.plan s i).retain t ≤ 1

variable (a : Study n m) (T : ℕ)

def spend (z : Design n m) : ℝ :=
  ∑ i, (a.price.1 i * z.1.2.1 i + a.price.2.1 i * z.1.2.2.1 i +
    ∑ j, a.price.2.2 i j * z.1.2.2.2 i j)

def station (z : Design n m) (s : Fin m) (i : Fin n) : Plan :=
  let p := localPlan a.grid z.2 s i
  { p with
    input := p.input + z.1.2.1 i
    output := p.output + z.1.2.1 i
    capacity := p.capacity + z.1.2.2.1 i
    demand := fun t => p.demand t + z.1.1 * a.request s i t }

theorem valid {z : Design n m} (hz : 0 ≤ z) (s : Fin m) (i : Fin n) :
    Valid (station a z s i) := by
  have v := local_valid a.grid z.2 s i
  have hp : 0 ≤ z.1.2.1 i := hz.1.2.1 i
  have he : 0 ≤ z.1.2.2.1 i := hz.1.2.2.1 i
  refine ⟨v.start.trans (le_add_of_nonneg_right he), add_nonneg v.input hp,
    add_nonneg v.output hp, v.charge, v.discharge, v.hours, v.retain, ?_⟩
  intro t
  let p := localPlan a.grid z.2 s i
  change p.retain t * (p.capacity + z.1.2.2.1 i) ≤ p.capacity + z.1.2.2.1 i
  rw [mul_add]
  exact add_le_add (v.bounded t) (mul_le_of_le_one_left he (a.decay s i t))

def Routed (z : Design n m) : Prop :=
  ∀ s t, t < T → ∀ i j, z.2 s t i j ≤
    a.grid.line s t i j + a.availability s t i j * z.1.2.2.2 i j

def Works (z : Design n m) : Prop :=
  z ∈ Set.Icc 0 a.upper ∧ Routed a T z ∧ ∀ s i, Feasible (station a z s i) T 0

theorem tests (z : Design n m) :
    Works a T z ↔ z ∈ Set.Icc 0 a.upper ∧ Routed a T z ∧
      ∀ s i, Test (station a z s i) T 0 := by
  unfold Works
  refine and_congr_right fun hz => and_congr_right fun _ => ?_
  exact forall_congr' fun s => forall_congr' fun i => feasible_iff (valid a hz.1 s i)

theorem inventory (s : Fin m) (i : Fin n) (t : ℕ) :
    Continuous (fun z => stock (station a z s i) 0 t) := by
  induction t with
  | zero => exact continuous_const
  | succ t ih =>
    simp only [stock, EnergyLib.Foundations.StorageOperations.storageStep, gain, drain,
      margin, station, localPlan, netInjection]
    simp only [station, localPlan, netInjection] at ih
    fun_prop

theorem compact : IsCompact {z | Works a T z} := by
  have box : IsCompact (Set.Icc (0 : Design n m) a.upper) := isCompact_Icc
  refine box.of_isClosed_subset ?_ (fun _ h => h.1)
  simp only [tests, Routed, Test, Set.ofPred_and, Set.ofPred_forall]
  refine isClosed_Icc.inter (IsClosed.inter ?_ ?_)
  · refine isClosed_iInter fun s => isClosed_iInter fun t => isClosed_iInter fun _ =>
      isClosed_iInter fun i => isClosed_iInter fun j => isClosed_le ?_ ?_ <;> fun_prop
  · refine isClosed_iInter fun s => isClosed_iInter fun i => ?_
    refine IsClosed.inter (isClosed_Icc.preimage (by fun_prop)) (IsClosed.inter ?_ ?_)
    · refine isClosed_iInter fun t => isClosed_iInter fun _ => isClosed_le ?_ ?_
      · simp only [margin, station, localPlan, netInjection]
        fun_prop
      · simp only [station, localPlan]
        fun_prop
    · exact isClosed_iInter fun t => isClosed_iInter fun _ =>
        isClosed_le continuous_const (inventory a s i t)

theorem bill : Continuous (spend a) := by unfold spend; fun_prop

/-- The best common load multiplier is attained, even with time-varying losses. -/
theorem best (B : ℝ) (start : ∃ z, Works a T z ∧ spend a z ≤ B) :
    ∃ z, Works a T z ∧ spend a z ≤ B ∧
      ∀ y, Works a T y → spend a y ≤ B → y.1.1 ≤ z.1.1 := by
  have c : IsCompact {z | Works a T z ∧ spend a z ≤ B} :=
    (compact a T).inter_right (isClosed_le (bill a) continuous_const)
  have f : Continuous (fun z : Design n m => z.1.1) := by fun_prop
  obtain ⟨z, hz, opt⟩ := c.exists_isMaxOn start f.continuousOn
  exact ⟨z, hz.1, hz.2, fun _ h b => opt ⟨h, b⟩⟩

/-- Inverse problem: least expenditure to guarantee a target. -/
theorem cheapest (q : ℝ) (start : ∃ z, Works a T z ∧ q ≤ z.1.1) :
    ∃ z, Works a T z ∧ q ≤ z.1.1 ∧
      ∀ y, Works a T y → q ≤ y.1.1 → spend a z ≤ spend a y := by
  have f : Continuous (fun z : Design n m => z.1.1) := by fun_prop
  have c : IsCompact {z | Works a T z ∧ q ≤ z.1.1} :=
    (compact a T).inter_right (isClosed_le continuous_const f)
  obtain ⟨z, hz, opt⟩ := c.exists_isMinOn start (bill a).continuousOn
  exact ⟨z, hz.1, hz.2, fun _ h b => opt ⟨h, b⟩⟩

/-- Spend as little as possible among plans attaining maximal service. -/
theorem efficient (B : ℝ) (start : ∃ z, Works a T z ∧ spend a z ≤ B) :
    ∃ z, Works a T z ∧ spend a z ≤ B ∧
      (∀ y, Works a T y → spend a y ≤ B → y.1.1 ≤ z.1.1) ∧
      ∀ y, Works a T y → z.1.1 ≤ y.1.1 → spend a z ≤ spend a y := by
  obtain ⟨x, hx, hb, opt⟩ := best a T B start
  obtain ⟨z, hz, hq, low⟩ := cheapest a T x.1.1 ⟨x, hx, le_rfl⟩
  exact ⟨z, hz, (low x hx le_rfl).trans hb, fun y h b => (opt y h b).trans hq,
    fun y h q => low y h (hq.trans q)⟩

/-- Empty battery at a receiving site. Import at rating during a two-hour
window, then disconnect for two one-hour periods at 4 kW each. -/
def window (l p e : ℝ) : Plan where
  firm := 0
  input := p
  output := p
  initial := 0
  capacity := e
  reserve := 0
  chargeEff := 4/5
  dischargeEff := 4/5
  demand t := if t = 0 then 0 else 4
  renewable t := if t = 0 then l else 0
  hours t := if t = 0 then 2 else 1
  retain _ := 1

theorem window_valid {l p e : ℝ} (hp : 0 ≤ p) (he : 0 ≤ e) :
    Valid (window l p e) := by
  refine ⟨he, hp, hp, by norm_num [window], by norm_num [window], ?_,
    fun _ => by norm_num [window], fun _ => by simp [window]⟩
  intro t
  simp only [window]
  split <;> norm_num

/-- The outage requires all three ratings simultaneously. -/
theorem required {l p e : ℝ} (hl : 0 ≤ l) (hp : 0 ≤ p) (he : 0 ≤ e)
    (ok : Feasible (window l p e) 3 0) :
    25/4 ≤ l ∧ 25/4 ≤ p ∧ 10 ≤ e := by
  have h := ((feasible_iff (window_valid hp he)).mp ok).2.2 3 le_rfl
  have hn : -l ≤ 0 := neg_nonpos.mpr hl
  let f := stock (window l p e) 0
  have h1 : f 1 = min e (4/5 * (min p l * 2)) := by
    norm_num [f, stock, EnergyLib.Foundations.StorageOperations.storageStep, gain, drain,
      margin, window, max_eq_right hl, max_eq_left hn]
  have step (t : ℕ) (ht : t ≠ 0) : f (t+1) ≤ f t - 5 := by
    unfold f
    rw [stock]
    refine (min_le_right _ _).trans ?_
    norm_num [EnergyLib.Foundations.StorageOperations.storageStep, gain, drain,
      margin, window, ht, min_eq_right hp, sub_eq_add_neg]
  change 0 ≤ f 3 at h
  have h2 : f 3 ≤ f 2 - 5 := step 2 (by decide)
  have h3 : f 2 ≤ f 1 - 5 := step 1 (by decide)
  have enough : 10 ≤ f 1 := by linarith
  rw [h1, le_min_iff] at enough
  obtain ⟨he', hu⟩ := enough
  exact ⟨by linarith [min_le_right p l], by linarith [min_le_left p l], he'⟩

theorem window_attained : Feasible (window (25/4) (25/4) 10) 3 0 := by
  apply (feasible_iff (window_valid (by norm_num) (by norm_num))).mpr
  refine ⟨by norm_num [Set.mem_Icc, window], ?_, ?_⟩
  · intro t ht
    interval_cases t <;> norm_num [window, margin, max_def]
  · intro t ht
    interval_cases t <;> norm_num [window, stock, gain, drain, margin,
      EnergyLib.Foundations.StorageOperations.storageStep, min_def, max_def]

theorem minimum_bill :
    IsLeast {b : ℝ | ∃ l p e : ℝ, 0 ≤ l ∧ 0 ≤ p ∧ 0 ≤ e ∧
      Feasible (window l p e) 3 0 ∧ b = 40*l + 80*p + 50*e} 1250 := by
  refine ⟨⟨25/4, 25/4, 10, by norm_num, by norm_num, by norm_num, window_attained,
    by norm_num⟩, ?_⟩
  rintro _ ⟨l, p, e, hl, hp, he, h, rfl⟩
  obtain ⟨a, b, c⟩ := required hl hp he h
  linarith

theorem one_hour_fails : ¬ Feasible (window (25/4) (25/4) 5) 3 0 := by
  intro h
  have low := (required (by norm_num) (by norm_num) (by norm_num) h).2.2
  norm_num at low

end EnergyLib.Expansion
