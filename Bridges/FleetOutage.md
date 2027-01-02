<!-- SPDX-License-Identifier: CC0-1.0 -->
# When only class averages of outage rates are known

The bridge imports CancerLib's `Trials.TwoStageDesigns` and EnergyLib's `lossOfLoadWeight` through `check-fleet.sh`. It adds no package to the default library build. Prepared with Claude assistance.

## Model

A fleet has two classes of generating units, each class with one size. For each class only the average outage rate is known. The units themselves may have different rates. Outages are independent, and there is one demand level. The quantity wanted is the chance that the units in service cannot cover demand.

Planning studies often give every unit of a class the average rate. The question is whether that is the worst case.

## Statement

* `lossOfLoad_le_equal`. For a given fleet and demand, a finite check with whole numbers settles it: if the equal split wins that check, then **no** choice of rates with the same class averages gives a higher loss of load.
* `lossOfLoad_eq_meanScore` and `measureReal_shortage`. The quantity is EnergyLib's `lossOfLoadWeight`, and it is the chance of a shortage for independent outage events.

## Worked example

Six units of 400 MW that fail 10% of the time on average, and ten units of 100 MW that fail 5% of the time on average: 3400 MW installed.

| Demand | With equal rates | Worst case over all rates with these averages |
| --- | --- | --- |
| 2000 MW | 0.1438% | the same (`lossOfLoad_le_2000`) |
| 2200 MW | 0.7127% | between 0.85% and 0.86% (`exists_hidden_risk_2200`, `lossOfLoad_le_2200`) |

At 2200 MW the equal split hides a fifth more risk. It is reached when nine of the small units never fail and the tenth is out half the time. So at this demand the class average alone does not bound the risk, and the rates of single units are worth collecting.

`tests/fleet_outage.py` recomputes the table with exact fractions, adds up all outage states directly for random fleets, and checks that 1,500 random choices of rates never beat the finite search.

## What is new here and what is not

For a single class of equal units, that the worst case is attained by rates with at most one value besides 0 and 1 is Hoeffding's theorem (*On the distribution of the number of successes in independent trials*, 1956), extended by Gleser (1975). The form with several classes is proved in [`CancerLib.Trials`](https://github.com/Svyable/CancerLib/blob/4455f05a91b1949d81fe1949bc9fd32f9a62e621/mathlib/CancerLib/Trials/TwoStageWorstCase.lean), where it bounds the false positive rate of two-stage cancer trials whose patients respond with different chances. Loss of load from independent unit outages is the standard capacity outage table of generation adequacy (Billinton and Allan, *Reliability Evaluation of Power Systems*). No claim of priority is made.

## Limits of the model

* Outages are independent. Shared causes such as weather, fuel supply or a common design fault can matter far more, and nothing here covers them.
* Units are in service or out. There are no partial outages, maintenance plans, storage, networks or renewable output.
* One demand level, not a load curve. A yearly expectation is a sum over hours, and each hour can have a different worst case.
* The class averages are taken as known. Estimation error is a separate question.
* The fleet is invented. No measured data, and no advice for a real system.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Foundations.Reliability
git clone https://github.com/Svyable/CancerLib .cancer
git -C .cancer checkout 4455f05a91b1949d81fe1949bc9fd32f9a62e621
lake env bash Bridges/check-fleet.sh .cancer
python3 -I tests/fleet_outage.py
```

The script compiles the bridge with warnings as errors, withdraws two CancerLib theorems that it uses in turn and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, makes seven edits that must then fail, audits the axioms of every declaration and replays the bridge in a fresh kernel.
