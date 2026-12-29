# Chronological investment

Base EnergyLib d0c036f0fdc3c36076a0ff3828b72ee5597f62aa. AI-assisted with OpenAI Codex. No new Lean dependencies. Import EnergyLib.Reliability.Expansion directly.

## Physical interpretation

Set Study.upper to the maximum service fraction (normally 1), finite converter, energy and directed line build limits, and operational flow limits. To avoid an unintended additional flow cap use existing capacity plus availability times maximum rating. Use nonnegative costs, loads and physical limits, a common time grid, valid base plans, and fractions in [0,1] for availability and retention. The mathematical compactness result only needs the documented Valid hypotheses and retention at most one. It even allows signed prices in the bounded box. Set the same opening inventory across paths if the operator cannot condition on a path. Additional cells start empty.

The single build is chosen before outages. Each known path has its own directed routing and battery dispatch. This is perfect path information for operations. There are no integer builds, capital lead times, AC effects or battery degradation. Take care with terminal conditions. The desk allows an empty terminal battery.

## Why it works

Regional.localPlan accounts for imports and exports. Recharge.feasible_iff gives actual dispatch from the clipped inventory test. Inventory depends continuously on the build, common load multiplier and routing by finite induction. Every constraint defines a closed subset of the compact product box. Maximizing the multiplier under the closed capital constraint gives best. Minimizing expenditure at that multiplier gives efficient, including ties. A feasible starting point is required. No convexity or unique optimum is assumed.

The example window aggregates two hours of constant upstream availability followed by two disconnected hours. At 80% discharge efficiency each 4 kW hour uses 5 kWh. Buying 10 kWh requires an input of 12.5 kWh over the charging window. Both line and converter must carry 6.25 kW. The receiver plan treats imports as available renewable power with curtailment. The example proofs cover this receiving-site reduction. They do not formalize the browser solver.

## Checking the desk

The two-path desk takes the minimum of available supply and surviving line rating at each step. With margin M, duration h, converter P, capacity E, efficiencies c,d and retention r, impose nonnegative closing stock bounded above by E, r times opening stock plus each of chP, chM and hM/d. Require M ≥ −P. For physical efficiencies these bounds give exactly the maximal stock recurrence by taking the minimum and induction. Surplus may be curtailed. The export includes the LP rows and a numerical dual bound for service, plus a reconstructed physical dispatch. The stock columns are lower witnesses and can differ from that dispatch.

Run lake build EnergyLib.Reliability.Expansion and lake env leanchecker --fresh EnergyLib.Reliability.Expansion. The outage-expansion workflow also generates the named axiom audit. Run node tests/expansion.test.js, python3 tests/expansion_lp.py (SciPy, optional) and node tests/expansion-browser.cjs with Playwright Chromium. The explicit-flow comparison solves separately for maximal service and minimal spending.
