<!-- SPDX-License-Identifier: CC0-1.0 -->
# Regional Desk

[Open the offline instrument](index.html) · [Regional Lean module](../../EnergyLib/Reliability/Regional.lean)

## One retirement split for every contingency

Choose the capacity retired at each site before learning which path occurs. Given a path, choose transfers across the full horizon. A zero directed rating removes that link during that interval. Subtract net imports from each site's load and run the [Recharge Desk](../recharge/README.md) battery test. All paths start afresh. If later events are unknown when operators act, an additional nonanticipativity constraint may reduce the feasible set.

* `Works` requires actual storage dispatch and state witnesses. `works_iff` eliminates them using the E065 trajectory theorem.
* `stock_joint` and `compact_choices` make every test closed inside the box of fleet and line limits. `best` attains the maximum of the **sum** of retirements over all splits and routings.
* `lower` keeps the same flows when firm units return. Scaling the retirement vector therefore attains every smaller nonnegative total. `optimal_interval` includes both endpoints whenever the system is feasible.
* `corridor_screen` and `corridor_bound` specialize to two nodes. For each time, subtract renewable output and battery output ratings from demand. Use the larger of the two directed ratings as a symmetric relaxation. Corridor Desk's `networkReserve_iff`, which combines the two site peaks and system peak from E066, bounds retirement by the original fleet minus this minimum reserve. A nameplate screen ignores the state of charge.

The Lean model permits any finite number of sites, paths and intervals. It uses the common installed fleet, nonnegative real directed transfers, net injection, and physical assumptions of E065. For an engineering interpretation align durations across sites, use nonnegative ratings and capacities, take efficiencies in (0,1] and retention in [0,1], and enforce reserve at boundaries. Surplus may be spilled. Reserve is checked after settlement. No AC physics, line losses, startup constraints or terminal refill are imposed.

## Why an hour of access matters

Each site starts with 10 kW firm. Only the east has storage. It starts empty, can hold 10 kWh, charges at up to 16 kW and discharges at up to 6 kW. Each conversion is 75% efficient, with 80% retention per interval. The two rows last an hour each.

| Hour | West load | West renewable | East load | Line limit |
| --- | ---: | ---: | ---: | ---: |
| Day | 10 | 20 | 10 | 18 |
| Night | 8 | 0 | 14 | 0 |

All entries are kW. East has no renewable generation. Retire 2 kW at each site. Lean's witness transfers 18 kW during the day. The east can spill some surplus. The desk can instead send 15⅓ kW, of which 2 kW covers the local gap and 13⅓ kW charges the battery. It reaches 10 kWh. After retention, 8 kWh yields 6 kWh, exactly covering the nighttime gap. Nighttime demand and the battery output cap force the system to retain at least 16 kW. `daylight_max` proves 4 kW is optimal.

If the line fails before charging, each region separately passes a power-only test at zero retirement. Yet the empty eastern battery cannot cover the last 4 kW after dark. `early_failure` rules out every retirement, including zero.

## How the calculator works

The desk handles two sites, up to two alternative line paths and six common intervals. Each path gets its own signed transfer bounded in both directions. For a margin m, duration h, input rating I and efficiencies c and d, the net stored increment is the minimum of three affine expressions

    c h I,    c h m,    h m / d.

This follows from c ≤ 1 ≤ 1/d. The linear program places the next inventory below retained stock plus each of the three expressions and below capacity, with reserve as a lower bound. Increasing any prior inventory helps every later bound because retention is nonnegative. Replacing these lower inventory witnesses by the clipped forward trajectory therefore works, and the calculator checks it explicitly. This LP reduction and the JavaScript simplex implementation are tested separately from Lean.

Exact integer dictionary pivots, primal feasibility, reduced costs and storage replay are checked before display. The display rounds. Avoid using rounded flows as dispatch instructions. A pivot limit produces an explicit error. Schedules need not be unique.

Run `python scripts/check-regional.py` with Python Playwright and Chromium (optionally set CHROMIUM). Run `python scripts/compare-regional.py` with Node, NumPy and SciPy. The second check compares 1,200 deterministic instances with a separate HiGHS formulation using explicit charge and discharge variables. It includes 542 infeasible instances. [Hosted checks](https://github.com/Svyable/EnergyLib/actions/runs/52395112032/job/162069218007).

OpenAI Codex assisted with the proofs, implementation, tests and documentation.

## Proof receipt

[Exact build, named audits and fresh replay](https://github.com/Svyable/EnergyLib/actions/runs/52394943411/job/162068634325) on `03fa8033fd960121af47f26c9676c8963d1619cf`, source blob `fab71f844343d5a60a6788e0cae7f47b1770b756`. Lean 4.36.0 and Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842. All 22 names use only propext, Classical.choice and Quot.sound. Reproduce with `lake build EnergyLib`, `#print axioms` on the declarations and `lake env leanchecker --fresh EnergyLib.Reliability.Regional`.
