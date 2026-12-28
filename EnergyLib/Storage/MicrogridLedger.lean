/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Foundations.Dispatch
public import EnergyLib.Foundations.Efficiency
public import EnergyLib.Foundations.StorageOperations
public import EnergyLib.Foundations.Units
import Mathlib.Tactic

/-!
# Chronological microgrid energy accounting

A prescribed dispatch uses grid-side power in kW and physical interval duration
in hours. Native EnergyLib conversion, storage and balance definitions provide
the energy ledger. We explicitly count charging, discharging and retention
losses, including losses in idle periods. This is accounting under supplied
recurrences, not a controller, optimized dispatch, battery safety guarantee,
or claim about a physical installation.

Motivated by Vladimir Kulanov's microgrid balance and SoC formalization,
https://github.com/flakeman/energy-systems-microgrid/tree/04cd9360c4ee9ab82564578b60a67fc87e3c02c4.
The donor assumes charge-only losses over unit periods; this independent
extension uses native EnergyLib definitions, both conversion losses, retention,
imports/exports and unequal durations. No donor code is copied.
-/

@[expose] public noncomputable section

namespace EnergyLib.MicrogridLedger

open scoped BigOperators
open EnergyLib.Foundations

/-- Lost kWh in each step from charge conversion, output conversion and retention.
Charge and discharge arguments are grid-side energies, not powers. -/
def intervalLoss (state retain charge discharge ηc ηd : ℝ) : ℝ :=
  Efficiency.conversionLoss charge ηc +
    (discharge / ηd - discharge) + (1 - retain) * state

/-- Net kWh entering the storage system in a balanced interval, computed from
external supply and demand as power × hours. -/
def outsideEnergy (supply imports demand exports hours : ℕ → ℝ) (i : ℕ) : ℝ :=
  Units.energyFromPower (supply i + imports i - demand i - exports i) (hours i)

/-- Account for the three losses using the interval's actual opening state. -/
def lossAt (state retain charge discharge hours : ℕ → ℝ) (ηc ηd : ℝ)
    (i : ℕ) : ℝ :=
  intervalLoss (state i) (retain i)
    (Units.energyFromPower (charge i) (hours i))
    (Units.energyFromPower (discharge i) (hours i)) ηc ηd

/-- The one-period balance identity is algebraic; positive discharge efficiency
is needed for physical interpretation, not for this totalized real identity. -/
theorem one_interval_balance (supply discharge imports demand charge exports hours
    state retain ηc ηd : ℝ)
    (hb : Dispatch.balance supply discharge imports demand charge exports) :
    Units.energyFromPower (supply + imports - demand - exports) hours =
      StorageOperations.storageStep state retain
          (StorageOperations.storedIncrement
            (Units.energyFromPower charge hours)
            (Units.energyFromPower discharge hours) ηc ηd) - state +
      intervalLoss state retain
        (Units.energyFromPower charge hours)
        (Units.energyFromPower discharge hours) ηc ηd := by
  unfold Dispatch.balance at hb
  have he : supply + imports - demand - exports = charge - discharge := by
    linarith only [hb]
  rw [he]
  unfold Units.energyFromPower StorageOperations.storageStep StorageOperations.storedIncrement
    intervalLoss Efficiency.conversionLoss Efficiency.conversionOutput
  ring

/-- Under physical sign and efficiency upper bounds, the loss cannot be negative.
The lower bound on discharge efficiency is essential because discharge is divided
by efficiency. -/
theorem intervalLoss_nonneg {state retain charge discharge ηc ηd : ℝ}
    (hs : 0 ≤ state) (hretain : retain ≤ 1) (hc : 0 ≤ charge)
    (hd : 0 ≤ discharge) (hηc : ηc ≤ 1) (hηd : 0 < ηd) (hηd1 : ηd ≤ 1) :
    0 ≤ intervalLoss state retain charge discharge ηc ηd := by
  have hcharge : 0 ≤ Efficiency.conversionLoss charge ηc := by
    unfold Efficiency.conversionLoss Efficiency.conversionOutput
    calc
      0 ≤ charge * (1 - ηc) := mul_nonneg hc (sub_nonneg.mpr hηc)
      _ = charge - charge * ηc := by ring
  have hdischarge : 0 ≤ discharge / ηd - discharge :=
    sub_nonneg.mpr ((le_div_iff₀ hηd).mpr (mul_le_of_le_one_right hd hηd1))
  exact add_nonneg (add_nonneg hcharge hdischarge)
    (mul_nonneg (sub_nonneg.mpr hretain) hs)

/-- Prefix conservation for an actual chronological trajectory. Endpoint change
alone cannot detect conversion or idle retention losses. No feasibility of the
supplied dispatch is asserted; both balance and state recurrence are hypotheses. -/
theorem prefix_balance (n : ℕ)
    (supply discharge imports demand charge exports hours state retain : ℕ → ℝ)
    (ηc ηd : ℝ)
    (hb : ∀ i < n, Dispatch.balance (supply i) (discharge i) (imports i)
      (demand i) (charge i) (exports i))
    (hs : ∀ i < n, state (i + 1) = StorageOperations.storageStep (state i) (retain i)
      (StorageOperations.storedIncrement
        (Units.energyFromPower (charge i) (hours i))
        (Units.energyFromPower (discharge i) (hours i)) ηc ηd)) :
    (∑ i ∈ Finset.range n, outsideEnergy supply imports demand exports hours i) =
      state n - state 0 +
        ∑ i ∈ Finset.range n, lossAt state retain charge discharge hours ηc ηd i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hp := ih (fun i hi => hb i (Nat.lt_succ_of_lt hi)) (fun i hi => hs i (Nat.lt_succ_of_lt hi))
    have hstep := one_interval_balance (supply n) (discharge n) (imports n) (demand n)
      (charge n) (exports n) (hours n) (state n) (retain n) ηc ηd
      (hb n (Nat.lt_succ_self n))
    have hrec := hs n (Nat.lt_succ_self n)
    simp only [Finset.sum_range_succ]
    unfold outsideEnergy lossAt at hp ⊢
    linarith only [hp, hstep, hrec]

/-- With cyclic stored energy, generation plus import less served demand and
export is exactly total dissipated energy, not necessarily zero. -/
theorem cyclic_balance (n : ℕ)
    (supply discharge imports demand charge exports hours state retain : ℕ → ℝ)
    (ηc ηd : ℝ)
    (hb : ∀ i < n, Dispatch.balance (supply i) (discharge i) (imports i)
      (demand i) (charge i) (exports i))
    (hs : ∀ i < n, state (i + 1) = StorageOperations.storageStep (state i) (retain i)
      (StorageOperations.storedIncrement
        (Units.energyFromPower (charge i) (hours i))
        (Units.energyFromPower (discharge i) (hours i)) ηc ηd))
    (hcyc : state n = state 0) :
    (∑ i ∈ Finset.range n, outsideEnergy supply imports demand exports hours i) =
      ∑ i ∈ Finset.range n, lossAt state retain charge discharge hours ηc ηd i := by
  simpa only [hcyc, sub_self, zero_add] using
    prefix_balance n supply discharge imports demand charge exports hours state retain ηc ηd hb hs

/-- For a cyclic trace with nonnegative actual losses, a zero net external
energy balance is equivalent to every recorded interval loss being zero.
The direction from aggregate to each step rules out hidden dissipative cycling. -/
theorem cyclic_zero_iff_each_loss_zero (n : ℕ)
    (supply discharge imports demand charge exports hours state retain : ℕ → ℝ)
    (ηc ηd : ℝ)
    (hb : ∀ i < n, Dispatch.balance (supply i) (discharge i) (imports i)
      (demand i) (charge i) (exports i))
    (hs : ∀ i < n, state (i + 1) = StorageOperations.storageStep (state i) (retain i)
      (StorageOperations.storedIncrement
        (Units.energyFromPower (charge i) (hours i))
        (Units.energyFromPower (discharge i) (hours i)) ηc ηd))
    (hcyc : state n = state 0)
    (hstate : ∀ i < n, 0 ≤ state i) (hret : ∀ i < n, retain i ≤ 1)
    (hchg : ∀ i < n, 0 ≤ charge i) (hdis : ∀ i < n, 0 ≤ discharge i)
    (hhours : ∀ i < n, 0 ≤ hours i)
    (hηc : ηc ≤ 1) (hηd : 0 < ηd) (hηd1 : ηd ≤ 1) :
    (∑ i ∈ Finset.range n, outsideEnergy supply imports demand exports hours i) = 0 ↔
      ∀ i < n, lossAt state retain charge discharge hours ηc ηd i = 0 := by
  rw [cyclic_balance n supply discharge imports demand charge exports hours state retain ηc ηd hb hs hcyc]
  have hn (i : ℕ) (hi : i ∈ Finset.range n) :
      0 ≤ lossAt state retain charge discharge hours ηc ηd i := by
    have hi' := Finset.mem_range.mp hi
    unfold lossAt Units.energyFromPower
    exact intervalLoss_nonneg (hstate i hi') (hret i hi')
      (mul_nonneg (hchg i hi') (hhours i hi'))
      (mul_nonneg (hdis i hi') (hhours i hi')) hηc hηd hηd1
  rw [Finset.sum_eq_zero_iff_of_nonneg hn]
  simp only [Finset.mem_range]

/-- Hypothetical two-interval dispatch: two hours at surplus 2 kW,
then one hour at deficit 2 kW. Charge efficiency 3/4,
discharge efficiency 2/3, no retention loss. -/
def demoSupply (i : ℕ) : ℝ := if i = 0 then 5 else 0
def demoDemand (i : ℕ) : ℝ := if i = 0 then 3 else 2
def demoCharge (i : ℕ) : ℝ := if i = 0 then 2 else 0
def demoDischarge (i : ℕ) : ℝ := if i = 0 then 0 else 2
def demoHours (i : ℕ) : ℝ := if i = 0 then 2 else 1
def demoState (i : ℕ) : ℝ := if i = 1 then 4 else 1

theorem demo_trace :
    (∀ i < 2, Dispatch.balance (demoSupply i) (demoDischarge i) 0
      (demoDemand i) (demoCharge i) 0) ∧
    (∀ i < 2, demoState (i + 1) = StorageOperations.storageStep (demoState i) 1
      (StorageOperations.storedIncrement
        (Units.energyFromPower (demoCharge i) (demoHours i))
        (Units.energyFromPower (demoDischarge i) (demoHours i)) (3/4) (2/3))) ∧
    demoState 2 = demoState 0 ∧
    (∀ i ≤ 2, StorageOperations.storageBounds 0 4 (demoState i)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi
    interval_cases i <;> norm_num [Dispatch.balance, demoSupply, demoDemand, demoCharge, demoDischarge]
  · intro i hi
    interval_cases i <;> norm_num [demoState, StorageOperations.storageStep,
      StorageOperations.storedIncrement, Units.energyFromPower, demoCharge, demoDischarge, demoHours]
  · norm_num [demoState]
  · intro i hi
    interval_cases i <;> norm_num [StorageOperations.storageBounds, demoState]

/-- The actual trajectory returns to its initial kWh, yet the external surplus
and dissipated energy are both exactly 2 kWh. -/
theorem demo_cyclic_two_kwh :
    (∑ i ∈ Finset.range 2, outsideEnergy demoSupply (fun _ => 0)
      demoDemand (fun _ => 0) demoHours i) = 2 ∧
    (∑ i ∈ Finset.range 2, lossAt demoState (fun _ => 1)
      demoCharge demoDischarge demoHours (3/4) (2/3) i) = 2 := by
  have he := cyclic_balance 2 demoSupply demoDischarge (fun _ => 0) demoDemand
    demoCharge (fun _ => 0) demoHours demoState (fun _ => 1) (3/4) (2/3)
    demo_trace.1 demo_trace.2.1 demo_trace.2.2.1
  have hnet :
      (∑ i ∈ Finset.range 2, outsideEnergy demoSupply (fun _ => 0)
        demoDemand (fun _ => 0) demoHours i) = 2 := by
    norm_num [Finset.sum_range_succ, outsideEnergy, Units.energyFromPower,
      demoSupply, demoDemand, demoHours]
  exact ⟨hnet, he.symm.trans hnet⟩

/-- Idling is not lossless when retention is below one: an idle 4 kWh battery
at 75% retention stores 3 kWh and dissipates 1 kWh. -/
theorem idle_retention_control :
    StorageOperations.storageStep 4 (3/4)
      (StorageOperations.storedIncrement 0 0 1 1) = 3 ∧
    intervalLoss 4 (3/4) 0 0 1 1 = 1 := by
  norm_num [StorageOperations.storageStep, StorageOperations.storedIncrement,
    intervalLoss, Efficiency.conversionLoss, Efficiency.conversionOutput]

end EnergyLib.MicrogridLedger
