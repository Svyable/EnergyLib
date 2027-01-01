<!-- SPDX-License-Identifier: CC0-1.0 -->
# Following line flow from two wrapped bus angles

The bridge imports WaveLib's `Sampling.Unwrap` and EnergyLib's `dcLineFlow` through `check-phasor.sh`. It adds no package to the default library build. Prepared with Claude assistance.

## Model

A phasor unit at each end of a line reports the voltage angle modulo one turn, with error at most ε radians. Between two reports each angle moves by at most S radians. If the frequency at each bus stays within Δ Hz of nominal and there are R reports per second, then S = 2πΔ/R. In the linearized lossless proxy the flow is b(θ − φ), so its change since the first report needs the number of whole turns at both ends. Errors are worst case, not random.

## Statement

* `exists_bounded_flowError_iff`. For b ≠ 0 and S > 0, some method of any kind follows the change in flow with bounded error for ever **exactly when** 2S + 4ε < 2π, that is Δ/R + ε/π < 1/2. At equality none does.
* `isLeast_flowError`. Below that limit the smallest possible worst-case error at report n is exactly 2|b| · min(2ε, nS). Unwrapping each end and subtracting attains it once nS ≥ 2ε.
* `exists_bounded_flowError_of_difference_iff`. A method that is only given the difference of the two raw readings needs 4S + 8ε < 2π, that is Δ/R + ε/π < 1/4. This is again necessary for every such method.

So unwrap each angle first and subtract afterwards.

## Worked example

`one_report_per_second`: R = 1, Δ = 0.3 Hz, ε = 1.8° = π/100. Then Δ/R + ε/π = 0.31, which lies between 1/4 and 1/2. Unwrapping each end keeps the error within 4ε = 7.2° of angle for ever. For the raw difference, let one end gain a quarter turn per report while the other loses it, and compare with the same motion reversed. The two raw differences are identical (0, ½, 0, ½, … of a turn) while the true angle differences part by one turn every report. `tests/phasor_angle.py` checks both halves in exact fractions.

At 30 reports per second the limit with the same ε is 14.7 Hz, far beyond any grid frequency deviation. The condition matters for slow reporting, decimated archives and long gaps, where R is the rate of the reports actually kept.

## What is new here and what is not

Unwrapping by nearest steps and its sufficiency are classical: K. Itoh, *Analysis of the phase unwrapping algorithm*, Applied Optics 21 (1982), and with noise M. Fanuel and H. Tyagi, [arXiv:2009.04850](https://arxiv.org/abs/2009.04850). The necessity for every decoder and the exact error come from [`WaveLib.Sampling.Unwrap`](https://github.com/Svyable/WaveLib/blob/5f2eadcaa382ab8aa1cb0ca9bf1a33bdf39ec54c/WaveLib/Sampling/Unwrap.lean). This bridge adds the two-ended statement and the halved limit for the raw difference. I did not find either in a short literature search, which is not a claim of priority.

## Limits of the model

* The two ends are bounded separately. If they are known to move together, as in a strongly coupled grid, their difference can move far less than 2S, and then subtracting first can be the better choice.
* ε covers everything that disturbs the reported angle, including clock error between the two units.
* The result is the change since the first report. The absolute flow also needs the turn count at that report.
* No AC power flow, losses, random noise, missing reports, instrument class or safety claim.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Foundations.Transmission
git clone https://github.com/Svyable/WaveLib .wave
git -C .wave checkout 5f2eadcaa382ab8aa1cb0ca9bf1a33bdf39ec54c
lake env bash Bridges/check-phasor.sh .wave
python3 -I tests/phasor_angle.py
```

The script compiles the bridge with warnings as errors, withdraws each of the three WaveLib theorems it uses in turn and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, edits six statements that must then fail, audits the axioms of every declaration and replays the bridge in a fresh kernel.
