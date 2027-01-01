<!-- SPDX-License-Identifier: CC0-1.0 -->
# When is more storage worth more than more generation?

A planner can buy generation, add storage or do both. What is the least
capital that covers the modeled demand in every specified weather trace
without purchases of backup energy?

[Grid theorem](../../EnergyLib/Grid/RenewableDesign.lean) ·
[Allocation proof](../../EnergyLib/Grid/TwoProjects.lean) ·
[Lean examples](../../tests/RenewableDesignAudit.lean) ·
[Exact rational cross-check](../../scripts/check-renewable-design.py)

## A two-hour example

Demand is 1 kWh and then 2 kWh. One budget unit spent on generation produces
1 kWh in the first hour and ¼ kWh in the second. One unit spent on storage
allows 1 kWh to move from the first hour to the second. The store starts
empty. There is no other supply. These are hypothetical returns per unit of
capital, with no energy purchase price in the model.

| Investment | Generation spend | Storage spend | Total |
| --- | ---: | ---: | ---: |
| Generation alone | 8 | 0 | 8 |
| Least-cost mix | 12/5 | 7/5 | 19/5 |

Here is the dispatch at the minimum. In hour one, produce 2.4 kWh, serve 1
and store 1.4. In hour two, generate 0.6 kWh and release 1.4. All 3 kWh
served came from generation. With no storage, hour two alone forces
generation spending of at least 8.

Write the expenditures as $x$ and $y$. The whole horizon needs
$5x/4 ≥ 3$. The second hour needs $x/4+y ≥ 2$. Multiply the first inequality
by $3/5$ and add the second. This proves $x+y ≥ 19/5$. Neither test alone
forces this budget. The dispatch above proves that equality works.

If the second hour has zero yield and the storage arc runs backward, no
amount of spending serves that hour. A zero return needs its own check.

## General rule

Fix a finite directed graph, a finite menu of scenarios and two continuously
scalable projects. Each project specifies its generation and additional
directed ratings *per unit of spending* in each scenario. Use nonnegative
base ratings and nonnegative gains. The same investment must work in all
scenarios. Dispatch can change after the full scenario is known.

For each scenario and subset of vertices form a row. Its requirement $r_i$
is signed net demand inside the subset minus existing import capacity. The
returns $a_i,b_i$ are each project's supply inside plus its added import
capacity. Internal transfers cancel. By [the routing theorem](directed-grid.md)
there is a dispatch exactly when every row satisfies $a_i x+b_i y ≥ r_i$.

1. **Test reachability.** If both returns vanish on a positive requirement,
   every budget fails. Always run this test before interpreting the price.
2. **Price each row.** Take $r_i/\max(a_i,b_i)$ for each positive denominator.
   This is a signed lower bound. Step 4 clips the final price at zero.
3. **Price opposing pairs.** For $a_i>b_i$ and $b_j>a_j$ include

   $$\frac{(b_j-a_j)r_i+(a_i-b_i)r_j}{a_i b_j-b_i a_j}.$$

4. **Take the maximum** of zero and these prices. At any passing budget $z$,
   choose the largest of zero and $(r_i-b_i z)/(a_i-b_i)$ over $a_i>b_i$
   as $x$. Spend $z-x$ on the second project. Every lower bound on $x$ fits
   below every upper bound precisely because of the paired tests.

`design_iff` proves the budget test. `attain` gives a plan at the exact price.
For positive feasible cost, `two_rows` and `two_scenarios` give a short
certificate of optimality. Keep the dispatches and the one or two binding
tests. Those tests rule out every cheaper split, even when there were
many scenarios to start with. Finding the tests by literal enumeration is
exponential in the vertex count. The theorem makes no runtime guarantee.

## How to check a proposed solution

The solver can be independent of the verifier. First check the proposed
dispatch against every arc limit and nodal balance in every scenario. For
a feasible plan of positive cost, `optimal_iff` says that the following
additional data suffice and always exist at an optimum.

Pick two scenario cuts $i,j$ and nonnegative weights $u,v$. Verify

- $u a_i + v a_j ≤ 1$ and $u b_i + v b_j ≤ 1$.
- $u r_i + v r_j = x + y$.

These inequalities put a price on the relief from each project. They
show that every competing plan must spend at least the proposed amount.
The two-hour example uses the whole horizon with weight 3/5 and the
second hour with weight 1. The weighted returns are 1 for each project.
The weighted shortfall is 19/5. Checking these two cuts avoids searching
through the other cuts. The dispatch checks still cover every scenario.

## A full year with two prices

The [rational checker](../../scripts/check-renewable-design.py) includes a
synthetic 8,760-hour stress test. Every day has twelve high-yield hours
and twelve low-yield hours. Demand is 1 kWh each hour. The first project
provides 1 or ¼ kWh per unit spent depending on the hour. The second adds
12 kWh of storage capacity per unit spent. Storage starts and ends empty.

Spending 8/5 on generation and 3/5 on storage charges the store by
0.6 kWh per high-yield hour and draws the same amount in each low-yield
hour. Peak stock is 7.2 kWh. The checker verifies every hourly balance
and every carry limit. Two prices then certify a minimum cost of 11/5.

| Cut | Requirement | Generation return | Storage return | Weight |
| --- | ---: | ---: | ---: | ---: |
| All hours | 8,760 | 5,475 | 0 | 1/7,300 |
| All low-yield hours | 4,380 | 1,095 | 4,380 | 1/4,380 |

The second cut counts exactly one incoming carry arc each day. The two
weights give each project a weighted return of 1. Changing one flow by
1 Wh or replacing the second price with the first fails the check.
This is an exact arithmetic regression on a constructed trace. It is
separate from the Lean proof and provides no evidence about weather.

## Using the model

Use kWh throughout a time-expanded graph. Build existing ratings and project
increments with [Chronology.capacity](../../EnergyLib/Grid/Chronology.lean).
Use only forward storage links. Account for initial stock as a real source
and required final stock as a load, or set both to zero. To study a
solar-only build, set the second project's gains to zero. To compare
two portfolios, normalize both profiles by their respective capital costs.

The result concerns divisible capital and ideal dispatch. It omits losses,
detailed battery power curves, AC power flow, financing, operating costs,
integer equipment choices and causal decisions within a trace. It gives
no guarantee about unmodeled weather or actual tariffs. Zero backup energy
purchases do not imply zero capital cost or energy creation.

## Reproduction

With the repository's pinned dependencies installed, run

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/RenewableDesignAudit.lean
lake env leanchecker --fresh EnergyLib.Grid.TwoProjects
lake env leanchecker --fresh EnergyLib.Grid.RenewableDesign
python3 scripts/check-renewable-design.py
```

The Python control enumerates exact vertices in the original investment
and dispatch variables on small grids. It uses a separate calculation for
the cut formula. The tests check arithmetic and examples. The universal
claim rests on the Lean proofs.
