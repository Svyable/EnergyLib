# Investment value of reliable warnings

Base EnergyLib f378538b081a20c834515e28e7cf68866411a02a. Import EnergyLib.Reliability.WarningCapital. AI-assisted with OpenAI Codex. No new dependency. For reproduction use the warning-capital workflow, including lake env leanchecker --fresh EnergyLib.Reliability.WarningCapital.

## Chronological model

A study inherits bounded assets and operations, continuous investment, conversion losses, retention and the opening stock from Expansion. Fix a common service target and require a feasible baseline. For each decision time the caller supplies pairs of paths indistinguishable under observed histories. Use equivalence classes with perfect recall, observations of current physical data and consistent initial states. A reliable warning splits classes. A purchase cannot depend on the report. Equal actions include each directed flow, accepted stored energy and the drain. Storage follows Recharge's canonical clipped policy. The result concerns this policy class. It makes no claim about arbitrary noisy forecasts or the optimality of canonical control under hidden current physical states.

These equalities are closed by continuity. Both minima exist. A warning fee breaks even exactly up to their difference. The difference vanishes precisely when a refined optimum can already be implemented with the old information. This prices investment at fixed service. EnergyLib PR #14 separately studies retirement under a fixed physical system.

## Two-site model

The desk solves a separate closed-form allocation problem. Exactly one feeder fails. Existing flexible energy H can be routed before failure. Dedicated backup is purchased before the warning and only covers its own site. All kWh are usable after losses. No time or local space constraint binds during prepositioning. Relabel so p ≤ r. Each site must buy at least its positive deficit after applying H. Without notice add the combined constraint x+y ≥ A+B−H. Buy the residual at rate p. The capital saving is p max(0,min(A,B,H,A+B−H)). At any H between the loads it reaches p min(A,B). Late information has no effect. Negative fees are subsidies.

Open docs/warningcapital/index.html locally. Run node tests/warningcapital.test.js and node tests/warningcapital-browser.cjs with Playwright Chromium. The browser uses bounded integer inputs. Numerical tests cover both site orderings, free backup and zero demand.
