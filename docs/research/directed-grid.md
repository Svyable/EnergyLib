<!-- SPDX-License-Identifier: CC0-1.0 -->
# When can energy reach demand?

[Try Dispatch Desk](https://svyable.github.io/EnergyLib/dispatch/) · [Import the library](../../EnergyLib/Grid.lean) · [Replay the example](../../tests/DispatchExample.lean)

## An 8 kWh day with 3 kWh unmet

West produces 8 kWh in the first hour. East needs 8 kWh in the second. A line from West to East can move 8 kWh in each hour. The two stores start empty and can carry 3 and 2 kWh respectively.

| Hour | West | East |
| --- | --- | --- |
| 1 | Produce 8, send 2, store 3, curtail 3 | Receive and store 2 |
| 2 | Release and send 3 | Release 2, receive 3, serve 5 of 8 |

Group both second-hour nodes into a set $S$. Only storage can enter this set. Its net need is 8 and its total import capacity is 5. This proves a lower bound of 3 on shortfall for **any** schedule. The table attains 3. Raising only the line capacity achieves nothing. Adding 3 kWh of storage at either location closes the gap.

## A flow and a cut certify one another

On a finite set of nodes let $d_i$ be demand less available production, and let $0\le f_{ij}\le C_{ij}$ be directed transfers. The residual $r_i=d_i+\sum_j(f_{ij}-f_{ji})$ is positive for unmet need and negative for unused supply. No node is required to use excess energy.

For an allowance $b$ per node, define $E_b(f)=\sum_i(r_i-b)_+$ with $(x)_+=\max(0,x)$. The exact value is

$$
\min_{0\le f\le C} E_b(f) =
\max_{S}\left[\sum_{i\in S}(d_i-b)-\sum_{i\in S,\,j\notin S} C_{ji}\right].
$$

1. **Lower bound.** Internal flows cancel in a regional sum. Its excess over the cut expression equals outgoing flow plus unused import capacity. Both are nonnegative. See [cut_identity and gap_le_excess](../../EnergyLib/Grid/Islands.lean).
2. **Attainment.** Minimize the sum of squared residuals on the compact capacity box. If $r_i<r_j$, either increasing $f_{ij}$ or cancelling $f_{ji}$ a little would improve this objective. Hence $f_{ij}=C_{ij}$ and $f_{ji}=0$. These local conditions define a balanced flow. See [Equalize](../../EnergyLib/Grid/Equalize.lean).
3. **All thresholds.** For the set $S_b=\{i:r_i>b\}$, the two slack terms vanish. These same flows certify all thresholds and the sets shrink as $b$ increases. At $b=0$, serving everyone is possible exactly when every cut has nonpositive gap. [Frontier](../../EnergyLib/Grid/Frontier.lean) also combines this argument with the [fleet cutoff theorem](../../EnergyLib/Reliability/FleetSecurity.lean) to minimize the sum of the $k$ largest positive shortfalls for every $k$ with one flow.

The desk finds one total-shortfall optimum by a separate maximum-flow algorithm. It makes no claim that this particular flow is balanced, fair, or optimal for other objectives. Its verifier reconstructs every edge and nodal balance, then checks equality with a cut. The proof of [certify](../../EnergyLib/Grid/Frontier.lean) uses only capacity feasibility and equality.

## Where time, forecasts and outages enter

**Hours.** [Chronology](../../EnergyLib/Grid/Chronology.lean) uses vertices $(t,i)$. Lines connect regions in the same hour. Storage connects only consecutive hours of the same region. The proof identifies incoming and outgoing stock on both sides of each boundary. Every initial block of hours must have nonpositive total net need. A later surplus cannot cover an earlier deficit. Prefix tests alone miss transmission bottlenecks, so the equivalence uses all sets of region-hours.

**Forecasts.** [Stability](../../EnergyLib/Grid/Stability.lean) compares two balanced flows with the same ratings. Consider the set of nodes where residuals fell despite higher net needs. The local transfer rules imply that net exports across the boundary of that set cannot have fallen. This contradicts the sum of residual changes. Monotonicity in both directions gives uniqueness of the residual vector even when flows differ. With absolute net-need errors bounded by $\varepsilon$, each rebalanced residual moves by at most $\varepsilon$. A uniform shift attains this bound on any nonempty grid. This compares two optimizations with known inputs.

**Outages.** In [Contingencies](../../EnergyLib/Grid/Contingencies.lean), an event may affect many nodes and lines at once. Its exposure $a_j(S)$ equals added need inside the cut plus damage to imports. For up to $k$ events, add the largest $k$ positive exposures to the original gap of each cut. Equivalently the increment is

$$
\min_{t\ge0}\left[kt+\sum_j(a_j(S)-t)_+\right].
$$

It suffices to test $t=0$ and nonnegative exposures. The maximizing event set can differ across cuts. Every admissible event set permits a new dispatch within the shortage budget exactly when every adjusted cut gap fits that budget. This removes event-set enumeration for a fixed cut. The family of cuts can still be exponential. Effects add and all post-event capacities must remain nonnegative. Events are observed before dispatch, including the complete path in a multi-hour application.

### A storage threshold that a normal day hides

Open **04 · Redundancy**. Two sources each have 8 kWh in hour one. Central needs 8 kWh in hour two. Either line can carry 3 kWh now and 5 later. Central can store 3. Both sources have the same storage rating.

| Storage per source | No outage | Worst single outage | Worst pair |
| --- | ---: | ---: | ---: |
| 5 kWh | 0 unmet | 0 unmet | 8 kWh unmet |
| 4 kWh | 0 unmet | 1 kWh unmet | 8 kWh unmet |

After losing either line, only Central’s store and the surviving source’s store can supply hour two. With 4 kWh at the source, the cut around that source and Central in hour two admits only 7 kWh. Sending 3 now and 4 later attains the bound. Losing both lines isolates Central completely.

For up to 12 region-hours and 64 assets, the desk checks every cut and groups incoming edges by directed line or store across **all** hours. It removes up to the requested number of assets with highest total exposure on that cut. It then solves the most damaging case and checks the schedule and cut independently. The JSON export covers this one affected network. The comparison across failures and the input translation are JavaScript computations.

## Recheck an exported schedule

The [fresh kernel replay](https://github.com/Svyable/EnergyLib/actions/runs/52769622314/job/163330766854) covers [these pinned grid modules](https://github.com/Svyable/EnergyLib/tree/21959c97179a4280e18123fa1f72ca982c099bdb/EnergyLib/Grid). The run checks 63 named grid declarations and the exported example against the standard Lean axiom allowlist. It also changes the 3 kWh claim to 2 kWh and requires Lean to reject it.

The offline desk takes whole kWh. Vertex numbers start at zero and run through regions first, then hours. Parallel arcs are summed per ordered pair for the Lean representation. The browser export includes only numeric data and fixed Lean syntax. Check the exported matrices and node order against the intended inputs. The [integer soundness theorem](../../EnergyLib/Grid/IntegerWitness.lean) lifts the finite witness to an optimality claim against every **real-valued** feasible flow on that matrix.

Run these commands from the project root with the pinned toolchain.

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true tests/DirectedGridAudit.lean
lake env lean -DwarningAsError=true tests/DispatchExample.lean
lake env leanchecker --fresh EnergyLib.Grid
node --test tests/dispatch.test.js tests/dispatch-stress.test.js tests/grid-balance.test.js
```

For a custom example with up to 12 region-hours, select **Export Lean proof** and run `lake env lean -DwarningAsError=true DispatchExample.lean` on the downloaded file in the project root. A successful check is required for each instance. The 12-node limit controls file size and does not guarantee a runtime. Larger grids support JSON verification. The browser itself and its translation from input data to matrices are outside the Lean proof.

## Why the reverse direction matters

Checking only that a line toward a higher residual is saturated can miss a corrective action. For example, take two nodes with net needs 0 and −1 and a single arc from the first to the second. Sending 1/6 on that arc leaves residuals 1/6 and −7/6. The only line toward the higher residual has zero capacity and satisfies the forward test. Cancelling the transfer eliminates the shortage. The proof therefore also requires zero reverse flow at a strict residual difference.

The [independent enumeration](../../tests/grid-balance.test.js) uses three nodes with all 64 directed unit-capacity patterns and all 27 net-need vectors with entries −1, 0 or 1. Each flow varies in steps of 1/6. The checks use integer arithmetic and never call the desk solver.

| Check | Cases |
| --- | ---: |
| Grid and flow combinations | 7,077,888 |
| Grid and threshold combinations with all eight cuts tested | 22,464 |
| Ordered pairs of forecasts at identical ratings | 46,656 |
| Grids with multiple balanced flows and one residual vector | 915 of 1,728 |
| Grids admitting a strictly suboptimal flow under only the forward test | 1,092 of 1,728 |

These counts describe the finite test design. The Lean results quantify over real transfers and arbitrary finite node sets.

## Model limits

Use consistent units throughout a graph. The examples use hourly kWh. Energy is divisible and storage is lossless with no separate charge or discharge rate. The desk assumes empty initial stores and no terminal requirement. In Lean, `Chronology.need` can include initial stock and a required terminal delivery over a nonempty horizon. Supply may be curtailed. Line limits are independent, with no phase angles, voltage constraints, resistive losses, or protection model. Ramping, cost, operational safety and causal dispatch under surprise events require separate models. The examples are synthetic.

This work extends the native net export and cut-capacity definitions (E072 and E075). AI assistance contributed to the proofs, implementation, checks and exposition.
