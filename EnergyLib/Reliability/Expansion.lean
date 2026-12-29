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

end EnergyLib.Expansion
