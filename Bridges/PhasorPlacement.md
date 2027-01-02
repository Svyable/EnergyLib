<!-- SPDX-License-Identifier: CC0-1.0 -->
# How far apart can phasor units be?

The two bridge files import WaveLib's `Sampling.UnwrapNetwork` and `Sampling.NetworkError` and EnergyLib's `dcLineFlow` through `check-placement.sh`. They add no package to the default library build. Prepared with Claude assistance.

## Model

A connected grid has phasor units at some of its buses. Each unit reports the voltage angle at its bus only up to whole turns, off by at most ε radians. Across each line the true angle difference is at most the limit of that line. There is one snapshot and no history. The quantity wanted is the true angle difference between units, including whole turns, which can exceed half a turn between distant buses. Errors are worst case, not random.

## Statement

* `exists_angles_iff`. For ε < π/4, one reconstruction gets every difference between units right within 2ε **exactly when** the units are connected by steps, from unit to unit, whose total limit along the best route is less than π − 2ε. The buses in between need no unit.
* `hops_iff`. With one limit L for every line, a step of k lines is allowed when kL + 2ε < π.
* `exists_flows`. With such a placement, one computation gives the flow on every line between two units within 2|b|ε, in the linearized lossless proxy b(θᵢ − θⱼ).

## Worked example

Take at most 30 degrees across any line and angles read within one degree. Units are within reach of each other when they are at most five lines apart (`five_lines_iff`): 5 · 30 + 2 < 180, but 6 · 30 + 2 is not.

| Units on a chain of lines | Outcome |
| --- | --- |
| at buses 0, 5, 10 and 12 | all differences known within 2 degrees |
| at buses 0, 6 and 11 | bus 0 is cut off: two states within every limit give the same reports and differ by 356 degrees |
| at two buses six lines apart | not enough in any connected grid (`not_exists_angles_of_six_lines`) |

`tests/phasor_placement.py` groups the units of a given placement and, where a placement fails, writes out the two states.

## What a placement that fails costs

[`PlacementError.lean`](PlacementError.lean) gives the best error that any method can guarantee for the angle between two units, for every placement (`isLeast_pairError`). It is a shortest path computation in which each route acts by a map instead of adding a length. With units at two buses only, at 30 degrees a line and one degree of reading error:

| Lines between the two units | Best guaranteed error |
| --- | --- |
| 5 | 2 degrees (`isLeast_pairError_five_lines`) |
| 6 | 180 degrees, as with no units at all (`isLeast_pairError_six_lines`) |
| 7 to 11 | 182 degrees (`tests/placement_error.py`) |
| any number, with one more unit within five lines of both | 2 degrees (`isLeast_pairError_relay`) |

Whenever the total limit between two lone units is within 2ε of half a turn, ignoring both reports is as good as any method (`isLeast_pairError_of_near_pi`).

## What is new here and what is not

Taking the nearest angle difference between neighbors is standard. The necessity for every method, also one that uses all reports at once, comes from [`WaveLib.Sampling.UnwrapNetwork`](https://github.com/Svyable/WaveLib/blob/ca825f68bc30f3d121b3f7f1cf8eb2a6ff0dd8d6/WaveLib/Sampling/UnwrapNetwork.lean), where the sources are listed. The exact error of a failing placement comes from [`WaveLib.Sampling.NetworkError`](https://github.com/Svyable/WaveLib/blob/ca825f68bc30f3d121b3f7f1cf8eb2a6ff0dd8d6/WaveLib/Sampling/NetworkError.lean), which credits Knuth's generalization of Dijkstra's algorithm (1977). Placement of phasor units for observability of the full state is a different and well studied question. This one only concerns whole turns. No claim of priority is made.

## Limits of the model

* The line limits are assumptions about the state of the grid. After a disturbance they may fail.
* Reports are taken at the same instant. Any timing error has to fit in ε.
* With a history of reports, turns can also be counted in time ([`PhasorAngle`](PhasorAngle.md)), which needs no limit on the lines but gives only the change since the first report.
* Power flow equations and measured flows, which would narrow the states, are not used.
* No random noise, AC power flow, instrument class or measured data.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Foundations.Transmission
git clone https://github.com/Svyable/WaveLib .wave
git -C .wave checkout ca825f68bc30f3d121b3f7f1cf8eb2a6ff0dd8d6
lake env bash Bridges/check-placement.sh .wave
python3 -I tests/phasor_placement.py
python3 -I tests/placement_error.py
```

The script compiles both files with warnings as errors, withdraws four WaveLib theorems that they use in turn and requires the unchanged file to fail on the missing name, withdraws two unrelated theorems and requires both to pass, restores the donors, makes twelve edits that must then fail, audits the axioms of every declaration and replays both files in a fresh kernel.
