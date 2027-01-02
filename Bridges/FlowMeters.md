# How many meters a line flow can use

A control room has meters on many lines and at many buses, each good within a known error, and wants the flow on one line that has none. It also knows that no line is above its limit. `FlowMeters.lean` says how many of the meters can matter for the best guaranteed answer: **fewer than there are buses**, whatever procedure is used. Prepared with Claude assistance.

It uses EnergyLib's own `dcLineFlow` and the theorem in `WaveLib.Recovery.WeightedSum` that for linear readings with bounded errors a weighted sum is as good as any procedure. EnergyLib's default build gets no new dependency.

## Statement

The state is the vector of bus angles. Each meter reads a linear function of the angles that does not change when all angles shift together, such as a line flow or a bus injection, within its own error bound.

* `exists_few_meters`. Suppose some way of using all meters gives a quantity within C, for every state in a convex set. Then a weighted sum of fewer meters than there are buses, plus a constant, is also right within C for all those states. The convex set can be the states that respect all line limits, a range of loads, or everything.
* `exists_few_line_and_bus_meters`. The same, written out for meters on lines and injection meters at buses.
* `no_bound_without_meter`. The number cannot be lowered. On a chain of lines with a meter on each, a procedure that ignores one meter has no finite error for the transfer between the two ends.

## What it is for

* **Checking a guarantee.** The short weighted sum is a certificate. Anyone can check its error with one inequality (`recovers_weighted_iff` in WaveLib) and no state estimator.
* **Deciding on a meter.** With trusted error bounds a further meter improves the guarantee for one quantity only if it replaces one of the few that carry it. If it does not, the reason to buy it is redundancy.

## Limits

* Redundant meters are still worth having. They expose a meter that is badly wrong, which the error bounds here exclude, and random errors partly cancel over many meters. The statement is about the worst case with honest bounds.
* Which meters carry the guarantee depends on the quantity. Different lines can need different ones.
* The angles follow the linearized lossless proxy. Nothing is said about AC power flow, voltages or a particular grid.

## Sources

The general theorem is classical: S. A. Smolyak (1965), C. A. Micchelli and T. J. Rivlin (1977), A. G. Sukharev (1986); the reduction to independent readings is Carathéodory's argument. That n − 1 independent measurements determine the angles of n buses is standard in state estimation. What the file adds is that no more than that can matter for a worst-case guarantee, for any convex set of states and any procedure, checked in Lean.

## Reproduction

```sh
python3 -I tests/flow_meters.py
git clone https://github.com/Svyable/WaveLib .wave
git -C .wave checkout 76dd6d9e6018e595215b8728fc25c76d7235b002
lake update
lake exe cache get
lake build EnergyLib.Foundations.Transmission
lake env bash Bridges/check-flowmeters.sh .wave
```

The script compiles the bridge with warnings as errors, withdraws the donor theorem and requires the unchanged bridge to fail on the missing name, withdraws an unrelated theorem and requires it to pass, restores the donor, breaks eight statements on purpose, audits the axioms of every declaration and replays the bridge in a fresh kernel. The Python control does not use the theorem: it lists the corners of the set of state differences that the meters leave open, for 250 small grids with line limits.
