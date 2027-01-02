<!-- SPDX-License-Identifier: CC0-1.0 -->
# Average outage rates: over units, not over weather

The bridge imports `MathFinLib.Probability.Laws.AveragedLoss` and EnergyLib's `scenarioEUE` through `check-classes.sh`. It adds no package to the default library build. Prepared with Claude assistance.

## Model

Generating units are sorted into classes of equal capacity. There is a finite set of weather states with known weights. In each state every unit is in service or out, independently of the others, at a rate that depends on the unit and on the state, and there is one demand. The quantity wanted is the expected energy that the units in service cannot serve.

Planning studies often give every unit the average outage rate of its class. Does that understate the unserved energy?

## Statement

* `scenarioEUE_le_classAverage`. Class averages taken **in each weather state** never understate the expected unserved energy, for any fleet, any rates and any demand.
* `isGreatest_meanUnserved`. If only the class averages are known, equal rates are the exact worst case.
* `three_units`. Averaging each unit **over the weather** first can understate it.
* `unequal_capacity_not_safe`. Units of different capacity may not share a class.
* `shortage_chance_not_safe`. The chance of a shortage has no such guarantee.

## Worked example

Three 100 MW units serve a demand of 200 MW. In nine hours of ten it is mild and every unit is out 5% of the time. In the tenth it is cold and the units are out 5%, 10% and 45% of the time (`three_units`).

| Rates used | Expected unserved energy per hour |
| --- | --- |
| Every unit in every state (exact) | 1.366 MWh |
| The class average in each state | 1.784 MWh, on the safe side |
| Each unit's average over all hours | 1.195 MWh, too low |

Two 1 MW units that are both needed and are out 20% and 60% of the time fall short 68% of the time. With the average rate for both, the model says 64% (`shortage_chance_not_safe`). [FleetOutage](https://github.com/Svyable/EnergyLib/blob/main/Bridges/FleetOutage.md) decides case by case when the average is safe for the chance of a shortage.

`tests/outage_classes.py` recomputes these numbers and tries 1,500 random fleets with exact fractions.

## What is new here and what is not

For a single class of equal units this is Theorem 3 of Hoeffding, *On the distribution of the number of successes in independent trials* (1956). [`MathFinLib.lossMean_le_gradeMean`](https://github.com/Svyable/mathfinlib/blob/387a5eed5f72efff8391a23e355cafa119f0833a/MathFinLib/Probability/Laws/AveragedLoss.lean) extends it to several classes of different size, for the loans of a credit portfolio. Here a unit is a loan and its capacity is the size of the loan. Expected unserved energy from independent unit outages is the standard capacity outage model (Billinton and Allan, *Reliability Evaluation of Power Systems*). No claim of priority is made.

## Limits of the model

* Given the weather, outages are independent. A shared fuel supply or a common design fault needs its own states.
* Units are in service or out. There are no partial outages, repair times, maintenance plans, storage, networks or renewable output.
* The class averages, weights and demands are taken as known. Estimation error is a separate question.
* The fleet is invented. No measured data, and no advice for a real system.

## Reproduction

The donor brings more packages than EnergyLib, so the bridge is built inside a checkout of it. Both pin the same Mathlib, and the script checks that.

```sh
python3 -I tests/outage_classes.py
git clone https://github.com/Svyable/mathfinlib .mathfinlib
cd .mathfinlib
git checkout 387a5eed5f72efff8391a23e355cafa119f0833a
lake exe cache get
lake build MathFinLib.Probability.Laws.AveragedLoss
lake env bash ../Bridges/check-classes.sh ..
```

The script compiles the bridge with warnings as errors, withdraws three donor results that it uses in turn and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, makes eight edits that must then fail, audits the axioms of every declaration and replays the bridge in a fresh kernel.
