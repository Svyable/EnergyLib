<!-- SPDX-License-Identifier: CC0-1.0 -->
# What does cutting plants fairly cost?

Several plants share lines that cannot carry all they could make, so some output has to be cut. Cutting for the largest total can shut one plant down for good. Fair cutting gives some of the total away. This page says how much at most, before any data about the lines is known. Prepared with Claude assistance.

[Lean proof](../../EnergyLib/Planning/FairShares.lean) · [Independent check](../../tests/fair_shares.py)

## Two fair rules

* **Proportional fairness:** no other feasible plan raises the sum of relative changes. On a convex set this is the plan with the largest product of outputs.
* **Equal percentages:** every plant runs at the same share of what it could deliver alone, as large as possible.

## Statement

There are n plants, M(j) is the most plant j can deliver with the others off, L is at least every M(j), and m = Σ M(j) / L. The feasible plans form a convex set.

* `exists_isProportionallyFair`, `IsProportionallyFair.unique`. On a compact convex set where all plants can run at once there is exactly one proportionally fair plan.
* `IsProportionallyFair.best_le`. It leaves every plant at least M(j)/n.
* `IsProportionallyFair.total_ge`. Its total is at least **(2√m − 1)/n** of any feasible total.
* `equalShare_total_ge`. Equal percentages keep at least **4m/(n + 1)²**, when output can always be lowered.
* `equal_guarantee_le`. The first guarantee is never the smaller one.
* `proportional_sharp`, `equal_sharp`. Both are attained, by k² and by 2k − 1 equal plants for every k ≥ 1.
* `exists_fair_curtailment`. Both facts about proportional fairness for plants behind shared lines, where plant j puts a given nonnegative or negative share of its output on each line and could run at capacity alone.
* `no_guarantee_without_convexity`. For plants that can only be switched between a few settings, the plan with the largest product can keep less than any given share of the best total.

For equal plants the guarantees are:

| Equal plants | Proportional | Equal percentages |
|---|---|---|
| 4 | 75% | 64% |
| 9 | 55.6% | 36% |
| 16 | 43.8% | 22.1% |

`four_equal_plants` states the first entry: with four equal plants, proportional cutting keeps at least three quarters of the best total and every plant keeps at least a quarter of its capacity.

## What is classical and what is added

The results are published. D. Bertsimas, V. F. Farias and N. Trichakis, [The price of fairness](https://www.mit.edu/~dbertsim/papers/Fairness/The%20Price%20of%20Fairness.pdf), Operations Research 59 (2011), prove both bounds and their sharpness. Z. Cao, Y. Ding and F. Granot, [arXiv:2311.18339](https://arxiv.org/abs/2311.18339), give the exact worst case for every n and every M; when √n is not a whole number it is better than the bound here. Proportional fairness and the networks in the sharp examples come from F. Kelly (1997, 1998). This module is a Lean proof of the two bounds, with the falsifier and the form for plants behind shared lines. We found no earlier Lean proof in a short search, which is not a claim of priority.

## Limits

* Totals count delivered output only. Prices, losses, start-up costs and what a plant earns are left out.
* Plans must form a convex set. Units that are on or off do not, and then there is no guarantee at all.
* The guarantees are for the worst case. On a given network the loss is often much smaller and can be computed.
* No claim that either rule is the right one, or that a grid operator uses it.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Planning.FairShares
lake env bash tests/check-fair-shares.sh
python3 -I tests/fair_shares.py
```

The script breaks fourteen statements on purpose and requires each to fail, audits the axioms of all 29 declarations and replays the module with all its imports in a fresh kernel.
