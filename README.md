<!-- SPDX-License-Identifier: CC0-1.0 -->
# EnergyLib

EnergyLib is a public research repository for reusable, auditable mathematical foundations of
energy systems and energy economics. The goal is to connect ideal models, exact certificates,
and existing verification libraries, while clearly separating proved mathematics from empirical
engineering claims.

[Open the tools](https://svyable.github.io/EnergyLib/) · [Use the library](#start) · [Theorem catalog](https://svyable.github.io/EnergyLib/catalog.json) · [Pick a task](https://svyable.github.io/EnergyLib/tasks/) · [Contribute](CONTRIBUTING.md) · [Cite](CITATION.cff)

## When do more panels stop saving battery capacity?

[Open the Storage Floor simulator](https://svyable.github.io/EnergyLib/storage-floor/) · [Worked example and exact calculator](docs/research/renewable-sizing.md) · [Lean proof](EnergyLib/Storage/RenewableSaturation.lean)

One kWh of demand in each slot and day profiles (3, 1, 0) and (0, 1, 3) give a sharp tradeoff.
Raising plant size from 3/4 to 1 reduces the required battery from 5/2 to 2 kWh.
Two consecutive dark slots prevent any further reduction. The general proof sizes a
lossless store and a scalable source for every order of a finite menu of day profiles.

[How many sites should share a battery?](docs/research/renewable-sites.md)
On these same profiles with site fees and quadratic costs, changing the plant,
battery and site count together cuts a synthetic bill from 21 to 20.75. The
[exact calculator](scripts/renewable_sites.py) returns the least cost and the
costs at adjacent counts. The proof covers every positive site count.

## What can run on otherwise curtailed power?

[Worked example and proof guide](docs/research/firm-surplus.md) · [Exact calculator](scripts/firm_surplus.py) · [Lean model](EnergyLib/Storage/FirmSurplus.lean) · [Upgrade theorem](EnergyLib/Storage/SplitSurplus.lean)

Two renewable profiles each average 3 kW. Either repeated alone can support 2 kW in the example. If their order can change, two dark hours can meet at a boundary. With 3 usable kWh the firm limit drops to 1.5 kW. Doubling generation cannot fix that gap. One additional usable kWh does.

The model proves when a steady load needs no imports, with direct supply, conversion losses, power limits and optional curtailment. The calculator identifies the limiting hours. No claim about real weather or zero total cost follows.

## What does assuming independent wind and solar hide?

[Open Dependence Desk](https://svyable.github.io/EnergyLib/dependence/) · [Worked examples and proof guide](docs/research/unknown-dependence.md) · [Lean proof](EnergyLib/Reliability/Dependence/Range.lean)

Records often give wind and solar separately, not how they move together. The
library computes the exact range of shortfall probability over every possible
dependence. If a study assuming independence reports *p*, the true value can
reach about √(2*p*) and no more. Two systems with identical wind and solar
records can need 0 and 12 GW of reserve to cover the same 13 GW.

## Which line can you least afford to lose?

[Open Line Trip Desk](https://svyable.github.io/EnergyLib/linetrip/) · [Worked examples and proof guide](docs/research/line-outages.md) · [Lean proof](EnergyLib/Grid/Kirchhoff/Redundancy.lean)

Power follows bus angles, so a dispatcher cannot pick each line's flow. Add a direct 4 MW line beside a 10 MW path, all with equal reactance, and deliverable power falls from 10 to 6 MW. A transport model reports 14.

Give each line a redundancy between 0 (a bridge) and 1. On a connected grid with *n* buses and *m* lines, redundancies total *m* − *n* + 1 whatever the reactances. Losing a line raises reactance-weighted energy by that line's own energy divided by its redundancy. These are linear DC power-flow results with fixed injections.

## How far ahead must an operator see?

[Open Foresight Desk](https://svyable.github.io/EnergyLib/foresight/) · [Worked examples and proof guide](docs/research/foresight.md) · [Lean proof](EnergyLib/Dispatch/Foresight/Price.lean)

A plant or battery with range *G* can always rise by *p* and fall by *q* each
period. Seeing *H* periods ahead matches perfect foresight exactly when
*G* ≤ (*p* + *q*)(*H* + 1). Below that, the least worst-case miss is half the
gap, and random choices do not reduce it. Certifying a plan with rolling
windows needs each rate alone to cover the range, so it always takes at least
as long a view and sometimes no window is long enough.

## Can the energy arrive in time?

[Open Dispatch Desk](https://svyable.github.io/EnergyLib/dispatch/) · [Proof guide and limits](docs/research/directed-grid.md) · [Lean modules](EnergyLib/Grid.lean)

West has 8 kWh in the first hour and East needs 8 kWh in the second. With storage limits of 3 and 2 kWh, only 5 kWh can move forward in time. The desk returns a schedule that delivers 5 and a cut proving no schedule can deliver more. Change the limits or load another grid, then export the numerical certificate or a small instance for Lean.

The native library treats arbitrary finite directed transport networks. It covers all shortage thresholds with one balanced flow, bounds the effect of forecast errors at each node, and gives an exact cut test for redispatch after up to *k* known events. This is a lossless planning model with independent line ratings and full knowledge of the horizon.

[Open the Outage Panel simulator](https://svyable.github.io/EnergyLib/outage-panel/) · [Which outages determine the reserve requirement?](docs/research/outage-panel.md) On a fixed grid with n vertices, at most n realized contingencies decide the full shortage curve. The exact [calculator](scripts/check-outage-panel.py) also returns the least uniform reserve for a specified shortage budget. Finding the list still enumerates regions.

## Is this project list close to the best one?

[Statement, example and limits](docs/research/price-certificate.md) · [Lean proof](EnergyLib/Planning/PriceCertificate.lean) · [Exact calculator](scripts/price_certificate.py)

Projects are done or not done and must fit several budgets at once. A price on each budget gives a bound that anyone can check by adding up. Some affordable list always comes within (number of budgets) × (largest project value) of every other, however many projects there are, and no smaller multiple works. In the example, prices of 1/2 and 1 prove that a list of four retrofits is the best of all.

## What does cutting plants fairly cost?

[Statement, examples and limits](docs/research/fair-shares.md) · [Lean proof](EnergyLib/Planning/FairShares.lean) · [Exact check](tests/fair_shares.py)

Plants behind shared lines cannot all run at full output. With four equal plants, proportionally fair cutting keeps at least 75% of the largest total on any network, and that share cannot be raised; equal percentages keep at least 64%. For plants that are only on or off there is no such guarantee. The bounds are those of Bertsimas, Farias and Trichakis (2011).

## Can line flow be followed from two bus angles?

[Statement, example and limits](Bridges/PhasorAngle.md) · [Lean bridge to WaveLib](Bridges/PhasorAngle.lean) · [Exact check](tests/phasor_angle.py)

Phasor units report bus angles only up to whole turns. With frequency within Δ Hz of nominal, R reports per second and angle error ε, both records together follow the flow for ever exactly when Δ/R + ε/π < 1/2. Subtracting the raw readings first halves that limit. At one report per second, 0.3 Hz and 1.8 degrees, unwrapping each end works and no method based on the raw difference does.

## Least capital for renewable service

[Worked example and proof](docs/research/renewable-design.md) · [Lean theorem](EnergyLib/Grid/RenewableDesign.lean)

Two projects can expand generation, storage or transmission. For a finite set of weather traces, the same investment must work in every trace. Each trace gets its own lossless dispatch. One or two grid cuts certify any positive feasible minimum, and a deficient cut with no return from either project proves impossibility. In the two-hour example, combining generation and storage reduces capital from 8 to 3.8 hypothetical units. All energy still comes from the generator.

## How often must a meter that rolls over be read?

[Statement, example and limits](Bridges/MeterRollover.md) · [Lean bridge to WaveLib](Bridges/MeterRollover.lean) · [Exact check](tests/meter_rollover.py)

A register that starts again after P kWh, read every h hours within ε kWh, gives the energy for ever exactly when (B − A)h + 4ε < P, where the power lies between A and B kW. Beyond that, a closed formula gives the energy per reading that no method can recover. A 16-bit watt-hour register on a load of up to 100 kW works every half hour. Every hour, any method can be wrong by 32.768 kWh per hour.

## How far apart can phasor units be?

[Statement, example and limits](Bridges/PhasorPlacement.md) · [Lean bridge to WaveLib](Bridges/PhasorPlacement.lean) · [Exact check](tests/phasor_placement.py)

One snapshot gives each bus angle only up to whole turns. The true differences between the units can be recovered exactly when the units are linked by steps, from unit to unit, whose total angle limit along the best route is less than 180 degrees minus twice the reading error. At 30 degrees a line and angles read within one degree, that is at most five lines per step. Two units six lines apart are already too few: the best guaranteed error jumps from 2 degrees to 180, as large as with no units. The [exact error](Bridges/PlacementError.lean) is known for every placement.

## How many meters can a line flow use?

[Statement, example and limits](Bridges/FlowMeters.md) · [Lean bridge to WaveLib](Bridges/FlowMeters.lean) · [Exact check](tests/flow_meters.py)

Fewer than there are buses. Each meter on a line or at a bus reads within its own known error, and the lines stay within their limits. Whatever guarantee all the meters together can give for the flow on one line, a weighted sum of fewer meters than buses gives it too. On a chain of lines none of them can be left out. Further meters still help to find one that is badly wrong, which this worst case leaves out.

## Do average outage rates hide blackout risk?

[Statement, example and limits](Bridges/FleetOutage.md) · [Lean bridge to CancerLib](Bridges/FleetOutage.lean) · [Exact check](tests/fleet_outage.py)

Often only the average outage rate of a class of power plants is known, and every plant is given that average. A finite check in whole numbers decides whether that is the worst case for a given fleet and demand. For six 400 MW units at 10% and ten 100 MW units at 5%, it is at 2000 MW. At 2200 MW the average gives a 0.71% chance of a shortage, and other rates with the same averages give more than 0.85%.

## Average outage rates over units, not over weather

[Statement, example and limits](Bridges/OutageClasses.md) · [Lean bridge to MathFinLib](Bridges/OutageClasses.lean) · [Exact check](tests/outage_classes.py)

Giving every power plant of a class the average outage rate of the class in each weather state never understates the expected unserved energy. Averaging each plant over the weather first can. In a small example the exact value is 1.37 MWh an hour, the first average gives 1.78 and the second 1.20.

## Reserve procurement under correlated outages

[Open Fleet Desk](https://svyable.github.io/EnergyLib/fleet/) · [Worked example and proof guide](docs/research/reserve-frontier.md) · [Constrained minimax theorem](EnergyLib/Reliability/SecureDispatch.lean)

For a one-hour model, fix the outage probabilities of individual units and allow any finite joint law. One distribution maximizes residual shortage for every reserve amount. With a normalized reserve price between zero and one, cover units whose outage probability meets or exceeds that price. Apply the separate N−k and causal ramp tests by projecting into their joint feasible interval. An empty interval certifies infeasibility. In the four-unit example, the hard tests move the optimum from 35 to 55 kW and raise the worst cost from 19.50 to 21.50 penalty units.

## First contribution: ideal finite-period storage sizing

For prescribed signed energy increments `net(k)`, let `P(k)` be their cumulative sum before
boundary `k`. Every feasible trajectory has state `initial + P(k)`. A free initial state makes
the minimum total storage capacity exactly

\[
\boxed{C_{\min}=r+\max_k P(k)-\min_k P(k)}
\]

where `r` is the reserve. The unique initial state at that minimum is `r−min P`.
The final state equals the initial state precisely when the cumulative net change is zero.
For example, increments (2, −5, 3) require capacity 5 and initial energy 3 when reserve is zero.

This is an ideal fixed-schedule certificate. No efficiency losses, power caps, dispatch
optimization, grid transactions, curtailment, safety or empirical forecasts are modeled.
[Englib's storage certificate](https://github.com/englib-community/Englib/blob/main/docs/kinds/storage.md)
is complementary: it checks actual per-step limits and efficiency. We do not duplicate that checker.

## Start

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true EnergyLib/Storage/PrefixCapacity.lean
lake env leanchecker --fresh EnergyLib.Storage.PrefixCapacity
```

The formal source uses pinned Mathlib. [The exact initial proof receipt](https://github.com/Svyable/EnergyLib/actions/runs/52343144700/job/161891367541) records 15 standard-only named declarations, warning-fatal build, and independent fresh kernel replay. [Demo tests](https://github.com/Svyable/EnergyLib/actions/runs/52343144700/job/161891368065) are separately green. A source-only workflow runs the focused build when Lean or pins change; manual workflow dispatch also runs named audits and fresh replay. A skipped or queued check is not a verified result.
No application or downstream library interoperability is claimed until the actual imports and
client theorem pass verification.

## Native catalog verification

The [full replay snapshot](docs/research/catalog-replay.md) checks 250 native theorem names and 100 foundation definitions. The [directed grid replay](https://github.com/Svyable/EnergyLib/actions/runs/52769622314/job/163330766854) adds 42 theorems across eight modules, bringing the combined inventory to 292 native theorems. The [live inventory](https://svyable.github.io/EnergyLib/catalog.json) is generated at build time. Each full-replay record binds the theorem to its source file, local imports and both dependency pins. Optional bridges have their own checks.

## Explore

[The public site](https://svyable.github.io/EnergyLib/) is generated from authored `docs/` plus current Lean source and exact proof receipts. A content-bound receipt marks only the matching source blob as verified; new or edited declarations are discovered, not silently certified. The static instrument demonstrates the exact integer prefix calculation. Its
visualization is illustrative and not a dispatch or device safety tool.

## Community foundations

Ten thematic Lean modules contain 100 distinct model definitions, with a corresponding [100-task community catalog](https://svyable.github.io/EnergyLib/tasks/) and [machine-readable backlog](docs/tasks.json). Each task is an open proposal with explicit acceptance and dependencies, not a proved theorem. Existing proof receipts remain separate. Model quantities have stated unit conventions rather than an additional competing dimensional type system.

## E065 · How much firm capacity can retire?

[Offline calculator](docs/retirement/index.html) · [Lean source](EnergyLib/Reliability/Retirement.lean) · [Build, named audit and fresh replay](https://github.com/Svyable/EnergyLib/actions/runs/52365053906/job/161966475045) · [Snowball technique](https://github.com/Svyable/snowball/blob/4163cadec7045af559e71a0ac4e587b0ec5e7bb3/references/shared-decision.md)

For a fixed fleet F and nonempty finite list of cases with available replacement P and demand D (all nonnegative kW in the application), a common retirement r works exactly when 0 ≤ r ≤ min(F, minᵢ(F + Pᵢ − Dᵢ)). One minimizing case determines the entire feasible set. A negative limit means the fleet is already short. The algebra holds over reals, and the witness needs a nonempty list.

The example has 100 kW firm and spare powers 42, 12, 21 kW. Retiring 12 kW leaves 88 + 18 = 106 kW at the evening peak. An extra watt fails. With 4 firm, 1 replacement and demand 6, even retiring zero fails. Available power is an input. Check sustained energy, outages, deliverability and reserves separately. No statistical or engineering guarantee follows.

Proof revision `636eba4c4523443edde914213dd326f157a43c26` builds on `585f02340fe1698cf24f9a85205bc6ff47aa418a` with Lean 4.36.0 and Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Reproduce with `lake build EnergyLib` and `lake env leanchecker --fresh EnergyLib.Reliability.Retirement`. The receipt names all eight declarations for `#print axioms`. Chromium passed mobile and desktop controls and 2,880 exhaustive small integer comparisons. Reproduce with Python Playwright and Chromium using `python scripts/check-retirement.py` at the repository root. Browser implementation and mathematical proof are separate.

OpenAI Codex assisted with proofs, examples, testing and documentation. No independent human review is claimed.

## Cite

Use [CITATION.cff](CITATION.cff) with the commit you used. Name the Lean theorem when you rely on a specific result.

## Contributing

Read [CONTRIBUTING.md](CONTRIBUTING.md), [START.md](START.md) and [ROADMAP.md](ROADMAP.md). Prefer one reusable theorem with a
real consumer, an attaining example or dropped-premise test, and independently reviewable scope.
Original code is licensed under 0BSD. Original documentation and data are dedicated under CC0-1.0. See [LIBLICENSE.md](LIBLICENSE.md) for the nonbinding covenant, applicable grants, and third-party rights.
