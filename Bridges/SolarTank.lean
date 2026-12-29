/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
import AgriLib.WaterIrrigation
import EnergyLib.Foundations.Renewables
import EnergyLib.Storage.DailyRefill
import EnergyLib.Storage.SolarLift

/-!
# From field to pump to storage

An opt-in client that imports both libraries, without making either depend on the other, and uses their own definitions:

* AgriLib supplies crop demand net of rain (`netIrrigationDemand`), the diversion needed at a
  given application efficiency (`grossIrrigationDemand`), pumping energy in joules
  (`pumpEnergy`) and the tank balance (`waterBalance`).
* EnergyLib supplies solar energy in kWh (`Renewables.solarEnergy`), the joule-to-kWh conversion
  (`Units.joulesToKwh`) and the smallest-store and repeating-day theorems.

Lightcone's irrigation pump bridge covers a pump that follows a smoothed copy of demand. Here the
pump may run whenever its own solar energy allows, and the choice of when is part of the problem.

Units: volumes in m³, lengths in m, density in kg/m³, gravity in m/s², irradiance in kW/m²,
hours in h. A prescribed nonnegative `loss` per period (for example evaporation) is included.
Head and efficiencies are constant; forecast error and pump start-up limits are not modeled.
-/

namespace SolarTank

open AgriLib.WaterIrrigation EnergyLib.Storage EnergyLib.Foundations

noncomputable section

/-- Physical parameters of the pumping plant and the field. -/
structure Plant where
  density : ℝ
  gravity : ℝ
  head : ℝ
  pumpEfficiency : ℝ
  panelArea : ℝ
  panelEfficiency : ℝ
  applicationEfficiency : ℝ
  density_pos : 0 < density
  gravity_pos : 0 < gravity
  head_pos : 0 < head
  pumpEfficiency_pos : 0 < pumpEfficiency
  panelArea_nonneg : 0 ≤ panelArea
  panelEfficiency_nonneg : 0 ≤ panelEfficiency
  applicationEfficiency_pos : 0 < applicationEfficiency

/-- What happens in each period, before any pumping decision. -/
structure Weather where
  cropDemand : ℕ → ℝ
  rain : ℕ → ℝ
  irradiance : ℕ → ℝ
  hours : ℕ → ℝ
  loss : ℕ → ℝ
  irradiance_nonneg : ∀ k, 0 ≤ irradiance k
  hours_nonneg : ∀ k, 0 ≤ hours k
  loss_nonneg : ∀ k, 0 ≤ loss k

variable (p : Plant) (w : Weather)

/-- Water leaving the tank in a period: gross irrigation demand plus prescribed loss. -/
def tankDraw (k : ℕ) : ℝ :=
  grossIrrigationDemand (netIrrigationDemand (w.cropDemand k) (w.rain k)) p.applicationEfficiency +
    w.loss k

/-- Volume the sun can lift in a period. -/
def sunLift (k : ℕ) : ℝ :=
  liftableVolume p.density p.gravity p.head p.pumpEfficiency
    (Renewables.solarEnergy (w.irradiance k) p.panelArea p.panelEfficiency (w.hours k))

/-- `pumped` and `state` run the field for `n` periods: pumping never uses more than the
period's solar energy, the tank follows AgriLib's water balance, and it stays within limits. -/
def Runs (n : ℕ) (reserve capacity : ℝ) (pumped state : ℕ → ℝ) : Prop :=
  (∀ k < n, 0 ≤ pumped k ∧
      Units.joulesToKwh (pumpEnergy p.density p.gravity (pumped k) p.head p.pumpEfficiency) ≤
        Renewables.solarEnergy (w.irradiance k) p.panelArea p.panelEfficiency (w.hours k)) ∧
    (∀ k < n, state (k + 1) = waterBalance (state k) (pumped k) 0
      (grossIrrigationDemand (netIrrigationDemand (w.cropDemand k) (w.rain k))
        p.applicationEfficiency) (w.loss k) 0) ∧
    ∀ k ≤ n, reserve ≤ state k ∧ state k ≤ capacity

/-- AgriLib clips net demand at zero, which is exactly the sign condition the storage theorem
needs: no assumption relating rain to crop demand is required. -/
theorem tankDraw_nonneg (k : ℕ) : 0 ≤ tankDraw p w k := by
  unfold tankDraw grossIrrigationDemand netIrrigationDemand
  exact add_nonneg (div_nonneg (le_max_left _ _) p.applicationEfficiency_pos.le) (w.loss_nonneg k)

theorem sunLift_nonneg (k : ℕ) : 0 ≤ sunLift p w k := by
  refine liftableVolume_nonneg p.density_pos p.gravity_pos p.head_pos p.pumpEfficiency_pos ?_
  unfold Renewables.solarEnergy
  exact mul_nonneg (mul_nonneg (mul_nonneg (w.irradiance_nonneg k) p.panelArea_nonneg)
    p.panelEfficiency_nonneg) (w.hours_nonneg k)

/-- The two libraries' vocabularies describe the same plans. -/
theorem runs_iff_supplies (n : ℕ) (reserve capacity : ℝ) (pumped state : ℕ → ℝ) :
    Runs p w n reserve capacity pumped state ↔
      Supplies n reserve capacity (state 0) (tankDraw p w) (sunLift p w) pumped state := by
  have henergy : ∀ k, (Units.joulesToKwh
      (pumpEnergy p.density p.gravity (pumped k) p.head p.pumpEfficiency) ≤
        Renewables.solarEnergy (w.irradiance k) p.panelArea p.panelEfficiency (w.hours k)) ↔
      pumped k ≤ sunLift p w k := fun k =>
    lift_energy_le_iff p.density_pos p.gravity_pos p.head_pos p.pumpEfficiency_pos _ _
  have hbalance : ∀ k, waterBalance (state k) (pumped k) 0
      (grossIrrigationDemand (netIrrigationDemand (w.cropDemand k) (w.rain k))
        p.applicationEfficiency) (w.loss k) 0 = state k + (pumped k - tankDraw p w k) := by
    intro k
    unfold waterBalance tankDraw
    ring
  unfold Runs Supplies Feasible
  simp only [henergy, hbalance, true_and]

/-- **Field to pump to storage.** For `n` periods the field can be watered from a tank of the
given capacity exactly when the capacity is at least the reserve plus the worst run of tank draw
in excess of what the sun can lift. -/
theorem field_pump_storage_iff (n : ℕ) (reserve capacity : ℝ) :
    (∃ pumped state, Runs p w n reserve capacity pumped state) ↔
      reserve + maxDrawdown (surplus (tankDraw p w) (sunLift p w)) n ≤ capacity := by
  rw [← exists_supplies_iff (fun k _ => tankDraw_nonneg p w k) (fun k _ => sunLift_nonneg p w k)]
  constructor
  · rintro ⟨pumped, state, h⟩
    exact ⟨_, pumped, state, (runs_iff_supplies p w n _ _ _ _).mp h⟩
  · rintro ⟨initial, pumped, state, h⟩
    exact ⟨pumped, state, (runs_iff_supplies p w n _ _ _ _).mpr ⟨h.1, rfl, h.2.2⟩⟩

/-- **Every day the same.** If weather and demand repeat every `day` periods, one plan waters the
field on every horizon exactly when a day's sun can lift a day's draw and the tank covers the
worst run inside two consecutive days. -/
theorem field_pump_storage_forever_iff {day : ℕ} (hday : 0 < day)
    (hdraw : ∀ k, tankDraw p w (k + day) = tankDraw p w k)
    (hlift : ∀ k, sunLift p w (k + day) = sunLift p w k) (reserve capacity : ℝ) :
    (∃ pumped state, ∀ n, Runs p w n reserve capacity pumped state) ↔
      0 ≤ cumEnergy (surplus (tankDraw p w) (sunLift p w)) day ∧
        reserve + maxDrawdown (surplus (tankDraw p w) (sunLift p w)) (2 * day) ≤ capacity := by
  rw [← supplies_forever_iff hday hdraw hlift (tankDraw_nonneg p w) (sunLift_nonneg p w)]
  constructor
  · rintro ⟨pumped, state, h⟩
    exact ⟨state 0, pumped, state, fun n => (runs_iff_supplies p w n _ _ _ _).mp (h n)⟩
  · rintro ⟨initial, pumped, state, h⟩
    refine ⟨pumped, state, fun n => (runs_iff_supplies p w n _ _ _ _).mpr ?_⟩
    exact ⟨(h n).1, rfl, (h n).2.2⟩

/-! ### A worked field -/

/-- A 36 m lift, a half-efficient pump and 2.941995 m² of 20 % panel. -/
def examplePlant : Plant where
  density := 1000
  gravity := 9.80665
  head := 36
  pumpEfficiency := 1 / 2
  panelArea := 2.941995
  panelEfficiency := 1 / 5
  applicationEfficiency := 4 / 5
  density_pos := by norm_num
  gravity_pos := by norm_num
  head_pos := by norm_num
  pumpEfficiency_pos := by norm_num
  panelArea_nonneg := by norm_num
  panelEfficiency_nonneg := by norm_num
  applicationEfficiency_pos := by norm_num

/-- A three-period day: the crop needs 0.8 m³ each period and the sun shines (1 kW/m² for one
hour) only in the middle one. -/
def exampleWeather : Weather where
  cropDemand := fun _ => 4 / 5
  rain := fun _ => 0
  irradiance := fun k => if k % 3 = 1 then 1 else 0
  hours := fun _ => 1
  loss := fun _ => 0
  irradiance_nonneg := fun k => by split_ifs <;> norm_num
  hours_nonneg := fun _ => zero_le_one
  loss_nonneg := fun _ => le_rfl

theorem example_tankDraw : tankDraw examplePlant exampleWeather = steadyDemand := by
  funext k
  norm_num [tankDraw, examplePlant, exampleWeather, grossIrrigationDemand, netIrrigationDemand,
    steadyDemand]

theorem example_sunLift : sunLift examplePlant exampleWeather = middayRefill := by
  funext k
  by_cases hk : k % 3 = 1 <;>
    norm_num [sunLift, examplePlant, exampleWeather, liftableVolume, Renewables.solarEnergy,
      middayRefill, hk]

/-- In the worked field the sun lifts exactly the daily draw of 3 m³, a one-day calculation
suggests 1 m³ of storage, and the exact answer for day after day is 2 m³. -/
theorem example_exact_tank (capacity : ℝ) :
    (∃ pumped state, ∀ n, Runs examplePlant exampleWeather n 0 capacity pumped state) ↔
      2 ≤ capacity := by
  have hdraw : ∀ k, tankDraw examplePlant exampleWeather (k + 3) =
      tankDraw examplePlant exampleWeather k := by
    intro k
    rw [example_tankDraw]
    rfl
  have hlift : ∀ k, sunLift examplePlant exampleWeather (k + 3) =
      sunLift examplePlant exampleWeather k := by
    intro k
    rw [example_sunLift]
    simp [middayRefill]
  rw [field_pump_storage_forever_iff examplePlant exampleWeather (by norm_num) hdraw hlift,
    example_tankDraw, example_sunLift, one_day_misses_midnight.1, one_day_misses_midnight.2.2]
  simp

end

end SolarTank
