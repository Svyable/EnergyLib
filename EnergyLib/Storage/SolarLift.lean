/-
Copyright (c) 2026 Sven Hardy Benson.
SPDX-License-Identifier: 0BSD
-/
module

public import EnergyLib.Foundations.Units

/-!
# Water lifted by an energy budget

Lifting volume `V` against constant head `H` with overall efficiency `η` takes
`density * gravity * V * H / η` joules, so an energy budget in kWh is the same thing as a cap on
volume. This turns a solar energy budget into the refill capability of `DailyRefill`.

Volumes, lengths and energies are plain reals with the units stated. `usGallon`, `foot`, `inch`
and `acre` are the exact international definitions in SI units, and the farm-unit formula used
by the Tank Desk calculator is proved to agree with the SI pumping energy.

Constant head and efficiency, no pump start-up threshold, no friction curve. Not an engineering
certification.
-/

@[expose] public section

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
