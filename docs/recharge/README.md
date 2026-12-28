<!-- SPDX-License-Identifier: CC0-1.0 -->
# Recharge Desk

[Offline instrument](index.html) · [Lean module](../../EnergyLib/Reliability/Recharge.lean) · [E065 outage comparison](../outage/README.md)

## Decision and model

Retire one amount r from F kW of firm supply before a known finite sequence. Each interval has demand D, available renewable power G, duration h > 0 and a retained fraction ρ applied once to the entering energy. Use nonnegative powers, 0 ≤ reserve ≤ starting charge ≤ capacity, 0 ≤ ρ ≤ 1 and charge and discharge efficiencies in (0,1] for physical interpretation. The order proof generalizes some of those restrictions, as documented in `Valid`.

At each interval compute the margin m = F − r + G − D. A deficit needs max(0,−m) kW, which must fit the discharge rating. Surplus can charge up to the input rating. Spilling any unused supply is allowed, including the surplus from the remaining firm fleet. Define

    gain  = ηc × h × min(input rating, max(0,m))
    drain = h × max(0,−m) / ηd
    next  = min(capacity, ρ × entering + gain − drain).

All three quantities are in stored kWh. Apply the reserve at the start and at every closing boundary. Check the lower limit before declaring a schedule feasible. No export, fuel, ramp, grid, startup, within-interval reserve or cyclic terminal constraints are assumed. This is deterministic adequacy for the stated path.

## Why the search works

The recurrence dominates every feasible choice of accepted charge by induction. Taking the smaller of the potential gain and the available room realizes it. The trajectory is continuous and nonincreasing in r, so when zero is feasible the feasible set is a closed interval with an attained maximum. If zero fails, no nonnegative retirement can help. The proof uses E065's `retirement_iff` and the native `storageStep` and `storageBounds` operations.

The clipping idea is also used by the separate [lossless spill development](https://github.com/Svyable/EnergyLib/blob/df0bbd551bf1c1c53b35485655791c1872dc36b2/EnergyLib/Storage/SpillCapacity.lean). Here retention and the retirement-dependent inflows require a different recurrence. The held module is not imported.

The instrument uses binary search on whole watts with exact integer fractions for the decision. The continuous maximum can exceed the displayed decision by less than one watt. Flow labels round to three decimal places. An empty battery and a sunny first hour permit retirement of 2 kW in the example. With 8 kW remaining firm and 20 kW renewable, demand of 10 kW leaves 18 kW. Charging takes 13⅓ kWh at 75% efficiency, filling the 10 kWh battery and spilling 4⅔ kWh. In the next hour 80% retention leaves 8 kWh, yielding 6 kWh at 75% discharge efficiency. This covers 14 kW demand together with the remaining firm supply. Reverse the same hours and even 10 kW of firm power falls short immediately.

## Reproduction

Run `lake build EnergyLib`, use `#print axioms` on the public declarations in `EnergyLib.Recharge`, then run `lake env leanchecker --fresh EnergyLib.Reliability.Recharge`. Use `python scripts/check-recharge.py` with Playwright and Chromium, optionally setting CHROMIUM to the executable. The [browser job](https://github.com/Svyable/EnergyLib/actions/runs/52384271187/job/162032400613) checked 360 and 1100 pixel layouts and 7,200 small cases against exhaustive search. The browser code is separate from the Lean verification.

OpenAI Codex assisted with the formalization, proof review, calculator, tests and documentation.

[Proof run](https://github.com/Svyable/EnergyLib/actions/runs/52383696138/job/162030416462) at `0bcd06b1b2481fb9ad43fb8e1d12d65714e8feba`. Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 22 declaration audits use only propext, Classical.choice and Quot.sound. Independent fresh replay passed.
