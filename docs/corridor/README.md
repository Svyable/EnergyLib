<!-- SPDX-License-Identifier: CC0-1.0 -->
# Reserve deliverability across one corridor

[Instrument](index.html) · [Lean source](https://github.com/Svyable/EnergyLib/blob/68784107eb92e4b3d3fbbff505b9ece75c9d85a8/EnergyLib/Reliability/Deliverability.lean) · [Verification log](https://github.com/Svyable/EnergyLib/actions/runs/52378521843/job/162012711541)

After each outage, write west and east demand minus available local supply as L and R. A negative value means spare capacity. The line limit K can change with the outage. All quantities are in kW. Install x and y once. Choose a signed west-to-east transfer f separately for each case.

The transfer must lie in both [−K,K] and [R−y,x−L]. This intersection is nonempty exactly when each site can meet its own deficit with full imports and both sites together cover the system deficit. This step requires K ≥ 0. The Lean proof chooses the lower endpoint of the intersection. The browser chooses the feasible transfer closest to zero. Both choices satisfy the same constraints.

For a nonempty finite list of cases define

* W = max(0, maxᵢ (Lᵢ − Kᵢ))
* E = max(0, maxᵢ (Rᵢ − Kᵢ))
* P = max(0, maxᵢ (Lᵢ + Rᵢ))

The site minima W and E can come from different cases. The exact minimum installed total is T = max(P, W + E). Every west allocation between W and T − E works with the remainder installed in the east. The calculator picks W.

## Decision example

Two alternative outages put a 40 kW deficit on opposite ends of a 5 kW line. Each end needs 35 kW locally, for 70 kW installed. Ignoring the line gives 40 kW. In the stranded-surplus preset the pooled need is zero, yet 15 kW must be installed in the east.

## Limits

A single lossless, symmetric corridor with free curtailment and fully usable local blocks. No deployment time, energy budget, voltage, grid loops or endogenous outage selection. The theorem does not justify applying three cuts to larger networks. The instrument accepts signed whole kW up to eight digits and nonnegative line limits. Its code and entered measurements are outside the Lean proof.

## Verification

Prepared with OpenAI Codex assistance. The authoring agent reviewed assumptions, the transfer sign, attainment and the stranded-surplus example. Maintainer review is separate.

* Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. Native imports are EnergyLib E066 and Transmission. No new Lean dependencies.
* Proof commit 68784107eb92e4b3d3fbbff505b9ece75c9d85a8, source blob 7381bf12a8b110c473b9b0789ac000cb656e584d. The branch-only verification trigger is removed in the packaging commit.
* Run `lake update`, `lake exe cache get`, `lake build EnergyLib`, then `lake env leanchecker --fresh EnergyLib`. The following audit runs with `lake env lean Audit.lean`.

```lean
import EnergyLib
#print axioms EnergyLib.Foundations.Reliability.corridor_iff
#print axioms EnergyLib.Foundations.Reliability.import_peak_iff
#print axioms EnergyLib.Foundations.Reliability.deliverable_iff
#print axioms EnergyLib.Foundations.Reliability.networkReserve_iff
#print axioms EnergyLib.Foundations.Reliability.networkReserve_least
#print axioms EnergyLib.Foundations.Reliability.stranded_surplus
#print axioms EnergyLib.Foundations.Reliability.networkReserve
#print axioms EnergyLib.Foundations.Reliability.deliverable
```

* `node tests/corridor.test.js` compares the calculator with direct transfer enumeration for 38,416 ordered pairs of scenarios and 55 placements per pair. It separately checks the displayed transfer and its minimum absolute value on that finite grid.
* With Python Playwright installed, `CHROMIUM=/path/to/chromium python tests/corridor_browser.py` checks the presets, invalid inputs, row controls and JSON export in a narrow viewport and the result on desktop.

Hosted verification passed on the proof revision. The warning-fatal build completed 6,404 jobs and all 30 theorem checks passed. The six new theorems and both new definitions depend only on propext, Classical.choice and Quot.sound. Fresh independent kernel replay passed. The browser tests and enumeration passed separately.
