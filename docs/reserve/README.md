# E066 • Contingency reserve

Prepared with OpenAI Codex assistance. The authoring agent performed the checks below. Maintainer review remains independent.

## Contract

One nonnegative, continuously divisible block of reserve can be delivered in any one of the listed cases. Use pre-contingency availability, demand and lost capacity in kW. The finite case set must be nonempty. The least block is the maximum of the row requirements, each equal to max(0, demand + loss − availability). No probabilities, duration, ramping, physical delivery validation or network constraints are inferred.

For a nonnegative loss the row splits exactly into baseline shortfall plus loss in excess of spare power. A negative loss breaks that identity. When no loss rises by more than ε ≥ 0, buying at most ε extra covers the new rows. The proof transports the old feasible block and allows the limiting row to change.

## Reproduction

* Base 585f02340fe1698cf24f9a85205bc6ff47aa418a, [proof revision](https://github.com/Svyable/EnergyLib/commit/8aecb326d860a86f8eebe4ee33f3b389fcda314b), [source](https://github.com/Svyable/EnergyLib/blob/8aecb326d860a86f8eebe4ee33f3b389fcda314b/EnergyLib/Reliability/Contingency.lean), Git blob 6227663d821ea312a43e9ee1f86f8af13defe84a.
* Lean v4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. The only direct imports are EnergyLib's Reliability and DemandSupply foundations. No new dependency. MathEconLib optimization, Englib equipment checks and physical or chemical models are outside this scalar adequacy contract. The audit and target separation follow the practices highlighted by Lightcone for Tau Ceti and DeepMind.
* [Hosted verification](https://github.com/Svyable/EnergyLib/actions/runs/52365736324/job/161968803767) on the proof revision. Temporary branch-only trigger restored to upstream configuration in the packaging commit. That later commit has the same Lean blobs. The task board remains the original 100-proposal snapshot.
* Use `lake update`, `lake exe cache get`, `lake build EnergyLib`, then `lake env leanchecker --fresh EnergyLib`. Run the audit below with `lake env lean Audit.lean`.

```lean
import EnergyLib
#print axioms EnergyLib.Foundations.Reliability.reserve_zero
#print axioms EnergyLib.Foundations.Reliability.reserve_mono
#print axioms EnergyLib.Foundations.Reliability.reserve_split
#print axioms EnergyLib.Foundations.Reliability.reserve_covers_iff
#print axioms EnergyLib.Foundations.Reliability.peakReserve_le_iff
#print axioms EnergyLib.Foundations.Reliability.peakReserve_least
#print axioms EnergyLib.Foundations.Reliability.peakReserve_stability
#print axioms EnergyLib.Foundations.Reliability.reserve_example
#print axioms EnergyLib.Foundations.Reliability.negative_loss_breaks_split
#print axioms EnergyLib.Foundations.Reliability.peakReserve
```

## Consumer and checks

Open [the reserve calculator](index.html). Use the 25 to 30 kW loss example for equality in the stability bound. Try split peaks to compare two balanced rows with an artificial 50 kW requirement assembled from incompatible extremes. The example concerns alternative scenarios only.

Run `node --test tests/reserve.test.cjs`. It compares the page script to direct integer feasibility search over 34,606 paired cases and checks the JSON brief payload. The browser accepts nonnegative whole kW up to nine digits per field and requires total loss no greater than availability. It is a separate implementation, not a verified compiler target.

The separate Chromium smoke test passed nine checks and JSON download at 375 and 1200 px viewport widths. To repeat it with Python Playwright, run `CHROMIUM=/path/to/chromium python tests/reserve_browser.py`.

The warning-fatal build, 24 named theorem checks and fresh kernel replay passed. The nine new theorems and the separately inspected peakReserve definition depend only on propext, Classical.choice and Quot.sound.
