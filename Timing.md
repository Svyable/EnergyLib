# Timing Desk · The price of a minute

AI-assisted with OpenAI Codex. EnergyLib base 461b2ac3ff3b4d3234860649ed1b502d5e453195, including OddVote from e7eadda5c2e82dc58b7effad2e47ad19422ca2b5. Optional pinned Svyable/matheconlib be6aed147eeeaeef264c4805275f0115e3586110. No new default package dependency.

## Contract and decision order

One of two equally likely sites needs D usable kWh. Dedicated backup costs p ≥ 0 per kWh and emergency purchases cost V ≥ 2p. Nonnegative usable slot capacities sum to H ≤ D. Each slot's entire capacity must be routed. Storage retains that energy until the event. There is no extra operating cost, power limit, network coupling, depletion or efficiency model. This is a prepositioning problem with expected recourse, without a hard service guarantee.

Choose a contract and dedicated batteries before the event. Each contract sets a listening duration, odd copy count, independent sensor error in [0, 1/2] and total fee. A copy takes one slot. Contracts must finish within the horizon. The symmetric channel can use any compatible failure-count law for the chosen length with the specified average failure b ≤ 1/4 and pair failure q. See OddVote.md. Nature need not use the same law for different lengths. After decoding, the remaining slots may depend on the binary alert. Earlier flows must be identical for both messages.

## Reduction

Write F for capacity strictly available after decoding, A = H − F. Count early deliveries as part of each site's dedicated inventory in NoisyWarning.lower. Subtract pA from that inventory cost. The relaxed lower bound is sharp because H ≤ D leaves enough room to position all A west.

With worst delivered error e and fee g the robust price is

    p(2D − H) − F max(0, p − eV) + g.

Send all early energy west. Buy D − H west. If eV < p buy D − F east and direct all remaining transfers to the reported site. Otherwise buy D east and continue west. The same contingent schedule bounds every compatible law. A law from OddVote.sharp forces this lower bound on every competing plan for that contract. Timing.saddle and Timing.joint give both directions, including attainment over an arbitrary nonempty finite menu. Timing.wait_iff compares two contracts. Timing.expired handles a lost window. Timing.reversal uses supplied error rates and aggregate energy blocks, independently of the calculator's search.

## Desk and replication

Open docs/timing/index.html offline. Constant throughput H/N per minute. Sensor error interpolates linearly between the two user rates (zero listening limit uses the initial rate). All feasible odd counts and integer listening times are compared with exact rational arithmetic. Skipping a report is equivalent to a zero-fee uninformative single copy finishing at the deadline with sensor error 1/2. The export contains the winning schedule, candidate fractions, contact masses and quadratic certificates in the format of OddVote.md. Dollar and kWh displays are rounded. JavaScript and its menu generation are tested separately from the formal model.

At 24 minutes, 8 kWh, 20% marginal and 4% pair failure, the desk chooses five minutes plus three copies. The first eight minutes send 8/3 kWh west. Buy 8/3 kWh east. The remaining 16/3 kWh follows the alert. The worst vote error is 12%. Expected emergency purchases cost $320, dedicated backup costs $800/3, and reporting costs $40. Nineteen copies after five minutes leave no adaptive capacity and cost $1,000 including fees.

Check out the pinned donor in .matheconlib, then run the following after lake update and lake exe cache get.

    lake build EnergyLib.Reliability.NoisyWarning
    lake env bash Bridges/check-timing.sh
    lake env bash -c 'LEAN_PATH="$PWD/.bridge:$LEAN_PATH" leanchecker --fresh Timing'
    node tests/timing.test.js
    python tests/timing_lp.py
    node tests/timing-browser.cjs

The workflow records git HEAD, source hash, Mathlib revision and named axiom audit. Browser tests require Playwright Chromium. The independent SciPy test solves the count LP, then optimizes explicit per-minute dispatch, batteries and four shortfalls. Locally 1,187 LP comparisons passed across 80 menus and 11,820 candidate checks passed. Use --live on the browser test to check the deployed Lightcone link and Copy Desk.
