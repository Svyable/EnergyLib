<!-- SPDX-License-Identifier: CC0-1.0 -->
# How much firm capacity can a battery replace during an outage?

[Open the offline desk](index.html) · [Lean source](../../EnergyLib/Reliability/Outage.lean)

A fleet has F kW firm before retirement. Each interval i has a constant net demand Dᵢ and duration hᵢ > 0 hours. The battery starts at B kWh, between reserve R and capacity C. Its grid-side power limit is P ≥ 0 kW, and its discharge efficiency η is positive. Take η ≤ 1 for the physical application. The model permits spilling surplus and excludes charging, leakage, ramps and network limits.

## An executable certificate

For retirement r, discharge qᵢ = max(0, Dᵢ − F + r). Keep F − r firm. The least discharge that covers each load is also the schedule using the least energy. Its boundary state after k intervals is

    B − (Σᵢ<ₖ qᵢ hᵢ) / η.

This state only falls. Using EnergyLib.Storage.exists_feasible_iff, checking the start and finish therefore checks every boundary. E065's retirement_iff connects discharge power to adequacy. The following conditions are necessary and sufficient for some actual dispatch and state trajectory.

* 0 ≤ r ≤ F
* r ≤ F + P − Dᵢ in every interval
* Σ qᵢ hᵢ ≤ E, where E = (B − R)η is the deliverable energy in kWh.

## A closed formula without a search over retirement levels

For every nonempty subset S of intervals take

    L(S) = (E + Σᵢ∈S (F − Dᵢ) hᵢ) / Σᵢ∈S hᵢ.

The minimum of F, all the power bounds and all L(S) is the signed ceiling. A negative minimum means even zero fails. Otherwise that minimum is attained. For an empty horizon the fleet bound alone remains.

Why subsets? Every subset's signed deficit is at most the total positive deficit. Conversely the subset of strictly deficient intervals recovers the positive deficit exactly, and if it is empty no discharge is needed. Summing signed deficits over the entire horizon alone can incorrectly credit a surplus as recharging. For example two one-hour loads 110 and 90 with F = 100 and E = 0 have zero net deficit, yet the first hour needs 10 kWh.

## Three-hour witness

With F = 100, P = 18, B = 30, R = 5, C = 40 and η = 0.8, 20 kWh can reach the grid. Serve 106 kW for one hour then 101 kW for two. Power alone allows 12 kW to retire. Both intervals together impose (20 − 6 − 2) / 3 = 4 kW. Retire 4 kW and deliver 10 then 5 kW. Stored energy falls from 30 to 17.5 to 5 kWh. Another watt requires an extra 3 Wh at the grid.

## Scope and reproducibility

The theorem is over real numbers and arbitrary finite horizons. The calculator enumerates all nonempty subsets for up to ten rows, compares integer ratios and rounds down to watts. The browser implementation is tested separately. From the repository root run `python scripts/check-outage.py` with Python Playwright and Chromium, optionally setting CHROMIUM to the browser path.

OpenAI Codex assisted with the formalization, demonstration, and tests. This is a deterministic adequacy model. It does not establish a probabilistic capacity credit or certify equipment.

## Verification

[Exact proof run](https://github.com/Svyable/EnergyLib/actions/runs/52379901077/job/162017446285) on `c2e0a5e9eec70cd02e1242ab6be6189184acf9c0`, based on E065 `4d4e611b66b2c7f5165d53292c6c8ae39fcae55c`. Lean 4.36.0, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Warning-fatal build, six named theorems and four definitions audited with only propext, Classical.choice and Quot.sound. Fresh replay passed. Reproduce with `lake build EnergyLib` and `lake env leanchecker --fresh EnergyLib.Reliability.Outage`.

Chromium at 360 and 1100 pixels passed. The solver matched direct enumeration in 19,968 two-interval cases. The browser test is separate from CI.
