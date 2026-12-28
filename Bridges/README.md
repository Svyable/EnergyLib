<!-- SPDX-License-Identifier: CC0-1.0 -->
# Grid Desk • fixed reserve on a directed network

Open docs/grid/index.html offline. The instrument accepts 2–8 sites and 1–12 alternative outage cases. Lean covers arbitrary finite site sets and nonempty finite outage lists. Prepared with OpenAI Codex assistance.

## Model

At each site i install xᵢ ≥ 0 kW before knowing the outage. In outage w let dᵢ be demand less surviving local supply. Choose directed, nonnegative flows bounded by the corresponding line limits. The requirement is dᵢ + net outward flow ≤ xᵢ. Surplus can be curtailed. Installed kW remain fully available. This is a static lossless model without energy depletion, phase laws, ramping, probabilities or safety certification.

For each set S, subtract all **incoming** capacity from its summed net demand to get its gap. Internal lines do not help. The EnergyLib cut API counts outgoing capacity, so the bridge transposes its arguments. The max-flow/min-cut test says a fixed plan works exactly when its capacity inside S covers this gap in every outage, for every S.

The smallest common block at each site is the largest positive gap divided by the number of sites in its group, maximizing the ratio over all outage/group pairs. The empty group contributes zero. The Lean theorem also establishes an attained least-cost unrestricted plan for arbitrary nonnegative unit costs, with matching prices for outage cuts. The uniform solution supplies a feasible starting point, even on disconnected graphs.

## Controls

* Hidden bottleneck. All singleton cuts and the whole network clear at zero, but C and D together need 12 kW and can import just 4. Uniform installation needs 4 kW per site. Installing 8 at C costs $8 versus $20 uniformly.
* Fractional optimum. Three alternative outages each force a different pair to cover 1 kW. Summing the three inequalities forces at least 3/2 kW in total. Half a kW at each site attains it.
* Two-region check. Reproduces the [Corridor Desk](https://svyable.github.io/EnergyLib/corridor/) alternating outage example.

The browser keeps the worst outage per group. A fraction-free simplex tableau on cut prices returns a fixed installation and matching lower bound. A residual-path max-flow calculation constructs an independent dispatch in each row. Integer-scaled checks enforce line limits, node balances, price feasibility and equality of the bounds. The JSON export includes the common denominator. The browser is separately tested and is outside the kernel proof.

## Reproduction

Use the EnergyLib Lean and Mathlib pins. Check out [MathEconLib #1745](https://github.com/matheconlib/matheconlib/pull/1745) at Svyable/matheconlib revision be6aed147eeeaeef264c4805275f0115e3586110. The donor retains its Apache 2.0 license. No donor code is copied into EnergyLib. This optional client imports GridCuts, which uses AidEntry from [#1666](https://github.com/matheconlib/matheconlib/pull/1666), FiniteLP and Farkas. The donor PRs are research dependencies, not a claim of upstream acceptance.

```sh
lake update
lake exe cache get
lake build EnergyLib.Foundations.Transmission
lake env bash Bridges/check-grid.sh /absolute/path/to/pinned/matheconlib
node tests/grid.test.js
npm install --no-save --package-lock=false --ignore-scripts playwright@1.56.1
npx playwright install chromium
node tests/grid-browser.cjs
```

The workflow reports the exact head and bridge blob, prints all public dependencies, and replays GridReserve in a fresh kernel. Inspect the [proof run](https://github.com/Svyable/EnergyLib/actions/runs/52383205577) and the checks on the packaged branch separately. The default EnergyLib import graph is unchanged.
