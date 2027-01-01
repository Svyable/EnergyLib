<!-- SPDX-License-Identifier: CC0-1.0 -->
# Which outages determine the reserve requirement?

On a fixed lossless directed grid with $n$ vertices, **at most $n$ realized contingencies** decide whether the operator can meet any common reserve level and any aggregate shortage budget. The operator sees all events before routing. The same list works for the entire curve, even if the worst contingency changes with the reserve level.

[Lean construction](../../EnergyLib/Grid/OutagePanel.lean) · [Sharpness proof](../../EnergyLib/Grid/OutagePanelSharp.lean) · [Exact calculator and tests](../../scripts/check-outage-panel.py)

## A three-bus example

Use kW for one interval. Bus 0 has a surplus of 6. Buses 1 and 2 each need 3. The directed lines from 0 to 1, 0 to 2 and 1 to 2 have ratings 5, 4 and 2. All other ratings are zero. At most one of three synthetic events occurs.

| Event | Change to net need | Loss of directed ratings |
| --- | --- | --- |
| 0 | +8 at bus 0 | None |
| 1 | +2 at bus 2 | 4 on each line out of bus 0 |
| 2 | +4 at bus 1 | 2 on the line from 0 to 1 |

Let $b$ be firm reserve at **each** bus. The calculator keeps three rows.

| Receiving region | Selected event | Gap after reserve | Where this event is uniquely worst |
| --- | --- | --- | --- |
| Bus 1 | 2 | $4-b$ | $3<b<4$ |
| Buses 1 and 2 | 1 | $7-2b$ | $1<b<3$ |
| All three buses | 0 | $8-3b$ | $0\le b<1$ |

At $b=0$, event 0 is worst. At $b=2$, testing only that event predicts 2 kW of shortage. Event 1 actually leaves **3 kW**. Its affected region needs 8, has 4 of local reserve and can import at most 1. Sending 1 from bus 0 to bus 1 attains this bound. At $b=7/2$, event 2 leaves half a kW at bus 1.

The worst minimum shortage is $\max(0,4-b,7-2b,8-3b)$. A budget of 3 kW requires exactly **2 kW per bus**. Eliminating shortage requires **4 kW per bus**. The total installed reserve is 6 and 12 kW respectively.

Run the [sample grid](outage-panel.json) from the repository root. Edit the JSON to test another small grid. Number buses and events from zero. Rows of each capacity or loss matrix are sending buses, columns are receiving buses. Use JSON integers or decimals for data, and integer, decimal or fraction arguments for queries.

```sh
python3 scripts/check-outage-panel.py docs/research/outage-panel.json \
  --reserve 0 --reserve 2 --reserve 7/2 --budget 3 --budget 0
```

## Compute the list once

Let $d_i$ be signed net need and $C_{ui}$ directed capacity. Event $j$ adds demand $s_{ji}$ and removes capacity $\ell_{jui}$. Effects add across any set $F$ of at most $k$ events. Every admissible set must leave all ratings nonnegative.

For each nonempty receiving region $S$, compute the baseline gap and each event's exposure.

$$
g(S)=\sum_{i\in S}d_i-\sum_{u\notin S, i\in S}C_{ui},\qquad
e_j(S)=\sum_{i\in S}s_{ji}+\sum_{u\notin S, i\in S}\ell_{jui}.
$$

1. Add the largest $k$ positive exposures to $g(S)$, using fewer when necessary. Keep the corresponding event set. Tied choices work. This uses the [existing exposure cutoff](../../EnergyLib/Grid/Contingencies.lean).
2. For each size $r$ from 1 through $n$, retain the largest resulting value $a_r$, an attaining region and its event set. Equal-size regions all lose $rb$ when the reserve is $b$. A discarded row can never overtake the retained one.
3. Compute the worst minimum shortage $V$ and the least uniform reserve for a budget $L\ge0$. The extra zero covers the empty region and the empty network.

$$
V(b)=\max\bigl(\{0\}\cup\{a_r-rb:1\le r\le n\}\bigr),\qquad
b_{\min}(L)=\max\bigl(\{0\}\cup\{(a_r-L)/r:1\le r\le n\}\bigr).
$$

The [grid budget theorem](../../EnergyLib/Grid/Frontier.lean) equates passing all cuts for one realized grid with existence of a routing. Any retained row that fails supplies both a region and a realized outage explaining the failure. Alternatively, deduplicate the event sets and solve the dispatch problems on that list.

## Why the size bound is sharp

Take $n$ isolated buses with zero base need. For each $1\le s\le n$, event $s$ raises net need by $2n-s$ at exactly $s$ buses. Allow one event. At $b=2n-2r$, event $s$ costs $s\max(0,2r-s)$. Event $r$ costs $r^2$. A competitor costs either zero or $r^2-(s-r)^2$, strictly less. Omitting event $r$ therefore makes the test pass at some budget that the full grid fails. All shocks and separating allowances are nonnegative. The lower bound concerns lists of actual scenarios that serve every query. A single query can have a single worst witness.

## How the papers informed the proof

Two ideas from the December 30, 2026 OpenAI preprints guided the construction.

- [XVIII, Theorem 1.1](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex#L219-L239) and its [discussion of velocities](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XVIII/paper.tex#L387-L406) distinguish branches that meet at one parameter. In the grid, two equal gaps can respond differently to a reserve change. Their slopes are the negatives of the region sizes.
- [XXIV, §5, finite test proof](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/XXIV/paper.tex#L1266-L1282) collects distinguishing places for competing tuples. In the grid, one extremal outage per slope suffices because inequalities with a common slope are ordered by intercept.

The proofs use finite optimization and EnergyLib's own network theorems. They assume no arithmetic claims from the papers. No mathematical priority claim is made.

## Reproduce and interpret

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/DirectedGridAudit.lean
lake env leanchecker -v --fresh EnergyLib.Grid.OutagePanel
lake env leanchecker -v --fresh EnergyLib.Grid.OutagePanelSharp
python3 scripts/check-outage-panel.py
```

Under `EnergyLib.Grid.Contingencies`, start with `exists_rows`. Use `Rows.budget_iff` to test a budget, `Rows.least_uniformReserve` to size the reserve and `exists_exactPanel` for the scenario bound. The lower bound is `Sharp.panel_lower_bound`.

The Python calculator accepts integers and exact fractions. Its regression compares the lines and the selected scenarios with an independent augmenting-path flow solver over all admissible events on small grids. It checks line intersections, intermediate allowances, reserve sizing, overlapping damage and the isolated family. Python is tested separately from Lean.

Finding the rows still examines $2^n-1$ nonempty cuts in this implementation. The $n$ retained rows answer subsequent queries in linear time. Recompute them if ratings, demand, the event model or $k$ change. Heterogeneous reserve changes need a different grouping. Independent directed ratings, lossless transport, unused surplus and full knowledge of the event set are assumed. On time-expanded graphs use kWh, count every bus-time vertex and assume the entire disturbance is known in advance. The model omits AC physics, ramping, causal response, probabilities and empirical reliability guarantees.
