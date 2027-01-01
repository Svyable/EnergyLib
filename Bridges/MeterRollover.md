<!-- SPDX-License-Identifier: CC0-1.0 -->
# Energy from a meter register that rolls over

The bridge imports WaveLib's `Sampling.SlipRate` and EnergyLib's `energyFromPower` through `check-meter.sh`. It adds no package to the default library build. Prepared with Claude assistance.

## Model

A meter adds up energy in a register that starts again at zero after P kWh. It is read every h hours and each reading is off by at most ε kWh. Between two readings the average power lies between A and B kW. A negative A allows export. The quantity wanted is the energy since the first reading. Errors are worst case, not random.

## Statement

* `exists_bounded_energyError_iff`. For A < B some method of any kind follows the energy with bounded error for ever **exactly when** (B − A)h + 4ε < P. At equality none does. Only the spread of the power counts, not its size: a steady base load costs nothing.
* `isLeast_energyError`. Below that limit the smallest possible worst-case error at reading n is exactly min(2ε, n(B − A)h/2).
* `energyError_mem_Icc`. Beyond the limit the loss has an exact rate. For 4ε < P let q be the first k ≥ 1 for which k(B − A)h overshoots a whole number of registers by less than P − 4ε, and p that number of registers. At every reading n the best worst-case error lies between n · Pp/(2q) and that plus half a register.

## Worked example

`sixteen_bit_register`: a 16-bit register of watt-hours holds P = 65.536 kWh, readings are rounded to the nearest watt-hour (ε = 0.0005 kWh), and the load is at most 100 kW.

| Readings | Power | Spread per reading | Outcome |
| --- | --- | --- | --- |
| every half hour | 0 to 100 kW | 50 kWh | known for ever, within 0.001 kWh |
| every hour | 0 to 100 kW | 100 kWh | every method can be wrong by 32.768 kWh per hour (`sixteen_bit_register_hourly`) |
| every half hour | −100 to 100 kW | 100 kWh | lost again, because the site can export |

The hourly case can be seen by hand. An idle site and one that draws 65.536 kW fill in the same record, since the second fills the register exactly once an hour.

So for a given register the longest safe interval is (P − 4ε)/(B − A). Missed readings count: if up to m in a row can be missing, h is m + 1 times the schedule.

## What is new here and what is not

Counting at most one rollover between readings is common practice. The necessity for every method, the exact error and the rate beyond the limit come from [`WaveLib.Sampling`](https://github.com/Svyable/WaveLib/blob/4f76547419ddbeccc868c52bebcdf4c5e1f53b04/WaveLib/Sampling/SlipRate.lean), where the sources are listed. This bridge adds the shift by the middle power, which turns a one-sided running total into a signal that moves both ways by half the spread. No claim of priority is made.

## Limits of the model

* ε covers everything that disturbs a reading, including the energy used between the scheduled and the actual time of reading.
* A register that is reset or replaced is not covered, nor is one with a known overflow flag, which carries more information.
* The result is the energy since the first reading, not the lifetime total.
* No random noise, meter class, billing rule or measured data.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Foundations.Units
git clone https://github.com/Svyable/WaveLib .wave
git -C .wave checkout 4f76547419ddbeccc868c52bebcdf4c5e1f53b04
lake env bash Bridges/check-meter.sh .wave
python3 -I tests/meter_rollover.py
```

The script compiles the bridge with warnings as errors, withdraws each WaveLib theorem on the loss rate that it uses in turn and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, makes six edits that must then fail, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control compares the rate with a search through all pairs of records that read the same.
