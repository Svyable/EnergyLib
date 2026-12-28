-- SPDX-License-Identifier: 0BSD
import EnergyLib.Storage.RefillCapacity
import EnergyLib.Foundations.Units
import EnergyLib.Foundations.Renewables

/-!
# Sizing a tank filled by a solar pump

The refill capability of `RefillCapacity` is obtained here from available electrical energy.
Lifting volume `V` against constant head `H` with overall efficiency `η` takes
`density * gravity * V * H / η` joules, so an energy budget is the same thing as a volume cap.

Volumes, lengths and energies are plain reals with the units stated. `usGallon`, `foot`, `acre`
are the exact international definitions in SI units, and the farm-unit formula used by the
browser instrument is proved to agree with the SI pumping energy.

Constant head and efficiency, no pump start-up threshold, no friction curve, no evaporation unless
it is added to demand. Not an engineering certification.
-/

namespace EnergyLib.Storage

open EnergyLib.Foundations

noncomputable section

/-- Volume (m³) that `energyKwh` can lift, with SI density, gravity and head and fractional
overall efficiency. -/
def liftableVolume (density gravity head efficiency energyKwh : ℝ) : ℝ :=
  3600000 * energyKwh * efficiency / (density * gravity * head)

/-- An electrical energy budget is exactly a cap on the lifted volume. -/
theorem lift_energy_le_iff {density gravity head efficiency : ℝ} (hρ : 0 < density)
    (hg : 0 < gravity) (hh : 0 < head) (hη : 0 < efficiency) (volume energyKwh : ℝ) :
    Units.joulesToKwh (density * gravity * volume * head / efficiency) ≤ energyKwh ↔
      volume ≤ liftableVolume density gravity head efficiency energyKwh := by
  unfold Units.joulesToKwh liftableVolume
  rw [div_le_iff₀ (by norm_num), div_le_iff₀ hη, le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith [h]

theorem liftableVolume_nonneg {density gravity head efficiency energyKwh : ℝ} (hρ : 0 < density)
    (hg : 0 < gravity) (hh : 0 < head) (hη : 0 < efficiency) (hE : 0 ≤ energyKwh) :
    0 ≤ liftableVolume density gravity head efficiency energyKwh := by
  unfold liftableVolume
  positivity

/-- **Solar-pumped tank.** With per-period solar energy budgets, demand can be met from a tank of
the given capacity exactly when the capacity is at least the reserve plus the worst run of demand
in excess of what the sun can lift. -/
theorem solar_tank_iff {density gravity head efficiency : ℝ} (hρ : 0 < density)
    (hg : 0 < gravity) (hh : 0 < head) (hη : 0 < efficiency) (n : ℕ) (reserve capacity : ℝ)
    {demand solarKwh : ℕ → ℝ} (hdemand : ∀ k < n, 0 ≤ demand k) (hsolar : ∀ k < n, 0 ≤ solarKwh k) :
    (∃ initial pumped state,
        (∀ k < n, 0 ≤ pumped k ∧
          Units.joulesToKwh (density * gravity * pumped k * head / efficiency) ≤ solarKwh k) ∧
        Feasible n reserve capacity initial (fun k => pumped k - demand k) state) ↔
      smallestStore n reserve demand
        (fun k => liftableVolume density gravity head efficiency (solarKwh k)) ≤ capacity := by
  have hleast := smallestStore_isLeast (demand := demand)
    (refill := fun k => liftableVolume density gravity head efficiency (solarKwh k)) n reserve hdemand
    (fun k hk => liftableVolume_nonneg hρ hg hh hη (hsolar k hk))
  constructor
  · rintro ⟨initial, pumped, state, hpump, hstate⟩
    exact hleast.2 ⟨initial, pumped, state,
      fun k hk => ⟨(hpump k hk).1, (lift_energy_le_iff hρ hg hh hη _ _).mp (hpump k hk).2⟩, hstate⟩
  · intro hcap
    have hfull := fullest_supplies (capacity := capacity) (reserve := reserve) hdemand
      (fun k hk => liftableVolume_nonneg hρ hg hh hη (hsolar k hk))
      (by unfold smallestStore at hcap; linarith)
    exact ⟨_, _, _, fun k hk => ⟨(hfull.1 k hk).1,
      (lift_energy_le_iff hρ hg hh hη _ _).mpr (hfull.1 k hk).2⟩, hfull.2⟩

/-! ### Farm units -/

/-- International foot in metres. -/
def foot : ℝ := 0.3048

/-- International inch in metres. -/
def inch : ℝ := 0.0254

/-- International acre in square metres: 43 560 square feet. -/
def acre : ℝ := 43560 * foot ^ 2

/-- US liquid gallon in cubic metres: 231 cubic inches. -/
def usGallon : ℝ := 231 * inch ^ 3

/-- One inch of water over one acre is exactly `6272640 / 231` (about 27 154.29) US gallons. -/
theorem acre_inch_eq_gallons : acre * inch = 6272640 / 231 * usGallon := by
  norm_num [acre, inch, foot, usGallon]

/-- Gallons lifted per kWh, head in feet, fractional efficiency, at water density 1000 kg/m³ and
standard gravity 9.80665 m/s². This is the formula in the browser instrument. -/
def gallonsPerKwh (headFeet efficiency : ℝ) : ℝ :=
  3600000 * efficiency / (1000 * 9.80665 * foot * usGallon * headFeet)

/-- The farm-unit pumping formula is the SI one after exact unit conversion. -/
theorem liftableVolume_farm_units {headFeet : ℝ} (hh : headFeet ≠ 0) (efficiency energyKwh : ℝ) :
    liftableVolume 1000 9.80665 (headFeet * foot) efficiency energyKwh =
      energyKwh * gallonsPerKwh headFeet efficiency * usGallon := by
  unfold liftableVolume gallonsPerKwh foot usGallon inch
  field_simp

/-- Numerical anchor shared with the browser tests: at 100 % efficiency and one foot of head, one
kWh lifts between 318 165 and 318 166 gallons. -/
theorem gallonsPerKwh_anchor : 318165 < gallonsPerKwh 1 1 ∧ gallonsPerKwh 1 1 < 318166 := by
  constructor <;> norm_num [gallonsPerKwh, foot, usGallon, inch]

end

end EnergyLib.Storage
