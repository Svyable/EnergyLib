<!-- SPDX-License-Identifier: CC0-1.0 -->
# Field to pump to storage: how small can the tank be?

Open `docs/tank/index.html` offline, or the [Tank Desk](https://svyable.github.io/EnergyLib/tank/) once merged. The bridge imports AgriLib's `WaterIrrigation` and EnergyLib's storage and unit modules through `check-tank.sh`. It adds no package to the default library build. Prepared with Claude assistance.

## Statement

Time runs in periods. In period k the field draws dₖ from the tank, which is AgriLib's gross irrigation demand plus any stated loss. The sun gives Eₖ kWh, enough to lift at most cₖ = 3,600,000 · Eₖ · η / (ρ g H) m³ by AgriLib's `pumpEnergy` formula. The operator chooses how much to pump, anything from 0 to cₖ. The tank must stay between a reserve R and its capacity C.

* `field_pump_storage_iff`. Some pumping plan waters the field for n periods **exactly when** C ≥ R + the largest value of Σ(d − c) over any run of consecutive periods (zero if no run is positive).
* `field_pump_storage_forever_iff`. If draw and lift repeat every day, one plan works on every horizon **exactly when** a day's lift covers a day's draw and C covers the worst run inside **two** consecutive days. One day is not enough. Runs longer than a day never matter.
* `Supplies.state_le_fullest`. Pumping whenever there is sun and room keeps the tank at least as full as any other plan from the same start.
* `lift_energy_le_iff`, `liftableVolume_farm_units`, `acre_inch_eq_gallons`. The kWh limit is exactly the volume limit, and the conversions to feet, acres and US gallons are exact.

## What is new here and what is not

The rule that storage must cover the largest cumulative deficit is classical: Rippl's mass curve (1883) and the sequent-peak algorithm (Thomas and Burden, 1963). `EnergyLib.Storage.SpillCapacity` already proves it for a store that may discard surplus, with the greedy policy and its maximality. This contribution imports that module and adds:

* refilling as a bounded decision, shown to need the same capacity (`exists_supplies_iff`);
* the repeating day with its exact two-day window (`supplies_forever_iff`);
* the solar energy to volume step and the AgriLib client.

The held Lightcone experiment [irrigation-pump-bridge](https://github.com/Svyable/lightcone/tree/research/irrigation-pump-bridge/experiments/irrigation-pump-bridge) joins the same three libraries with a pump that follows smoothed demand through WaveLib. There the pump rate is prescribed. Here it is chosen, subject to the sun.

## Attaining example and controls

* `example_exact_tank`. Crop need 0.8 m³ per period at 80 % application efficiency, 36 m lift, 50 % pump, 2.941995 m² of 20 % panel, one hour of 1 kW/m² in the middle of three periods. Lift equals draw over the day (3 m³). A midnight-to-midnight count suggests 1 m³. The exact answer is 2 m³.
* `one_day_misses_midnight`. The same arithmetic with no farm attached.
* `forced_inflow_control`. If draws could be negative (rain that cannot be refused) the formula fails. AgriLib clips net demand at zero, so the field model always meets the condition.
* `empty_start_control`. A tank of the right size that starts empty can still fail. The theorem lets the starting level be chosen.

## Repeating schedules and arbitrary switches

[PeriodicRefill](../EnergyLib/Storage/PeriodicRefill.lean) proves that requiring the plan to repeat immediately costs no extra capacity. The displayed second day of the full-start rule gives the largest level at each boundary among daily cycles. In the three-period example a cycle must start at 1 m³, even though a transient plan can start at 2 m³.

[SwitchingDays](../EnergyLib/Storage/SwitchingDays.lean) handles a menu of equal-length demand and refill profiles. Any profile may follow any other, including itself. For a finite nonempty menu, check that each day's refill limit covers its total demand. If one fails, repeating it exhausts every finite store. Otherwise compute three maxima across the menu, with empty intervals allowed.

| Quantity | Deficit to maximize |
| --- | --- |
| W | Any consecutive periods within one day |
| S | A suffix ending at midnight |
| P | A prefix starting at midnight |

The exact capacity is **R + max(W, S + P)**. A deficit crossing midnight can only decrease when whole intervening days are included. Conversely the worst suffix and worst prefix can occur back to back. The operator can start full and pump the smaller of the current limit and the space available after the current draw. Even complete foreknowledge cannot lower this capacity.

For a draw of 1 m³ in each of two periods, compare limits (2, 0) and (0, 2) m³. Either day repeated alone needs 1 m³ above reserve. Following the first with the second forces two dry periods and needs 2 m³. This attains the general factor of two in `allOrders_double`. Tank Desk itself still calculates one repeating day.

## Limits

Constant lift and efficiency, known sun and demand, full use of panel power, draws that are not negative. No evaporation or leakage unless entered as a loss, no cloudy spells, no well yield, pump curve, or start-up threshold. Within a period, rates are taken as steady. A planning aid, not an engineering certification.

The browser is a separate program and is not kernel checked. It uses exact fractions and rounds the tank up. `tests/tank.test.js` compares it with the Lean examples and with direct enumeration on random repeating days.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env bash Bridges/check-tank.sh /absolute/path/to/AgriLib
node tests/tank.test.js
node --test tests/tank-switching.test.js
npm install --no-save --package-lock=false --ignore-scripts playwright@1.56.1
npx playwright install chromium
node tests/tank-browser.cjs
```

AgriLib is pinned at 6305233bfad36840de9a55c5a881d64c0d73f51b. The script compiles with warnings as errors, checks every named declaration against propext, Classical.choice and Quot.sound, and runs `leanchecker --fresh TankAudit` on a combined module importing the bridge and both extensions.

## Receipt

Proof commit [f6042898cf44eb73ad2e7111a52df8485730ad2d](https://github.com/Svyable/EnergyLib/tree/f6042898cf44eb73ad2e7111a52df8485730ad2d). [Lean job](https://github.com/Svyable/EnergyLib/actions/runs/52585430454/job/162712948720): warning-fatal build, 50 named declarations audited, fresh kernel replay passed. [Calculator job](https://github.com/Svyable/EnergyLib/actions/runs/52585430454/job/162712949402): number checks, then Chromium at phone and desktop size.

| Source | Git blob |
| --- | --- |
| Bridges/SolarTank.lean | 5c5c8538347d22b7cbab9d451ddb81ab82047d9c |
| EnergyLib/Storage/DailyRefill.lean | e6af018069fd3ef9200fec945b21885afc842c73 |
| EnergyLib/Storage/SolarLift.lean | 81c6778109dad256a468baa394d3419bf3bf8350 |
| AgriLib WaterIrrigation at the pin | 3df11b698857fdc5dbc83eb5d8f37279c3b6b691 |

Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Axioms: propext, Classical.choice and Quot.sound only.
