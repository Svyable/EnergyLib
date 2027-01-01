<!-- SPDX-License-Identifier: CC0-1.0 -->
# How many renewable sites should share a battery?

The cheapest site count can change when the plant and battery are resized.
For the [two twilight profiles](renewable-sizing.md), use the synthetic prices
in [this input](renewable-sites.json). The units are normalized plant capacity,
kWh of usable storage and a single currency.

| Sites | Total plant | Storage | Cost |
| ---: | ---: | ---: | ---: |
| 2 | 1 | 2 | 21 |
| 1 | 1 | 2 | 22 |
| 1 | 3/4 | 5/2 | 83/4 |

At two sites, the first row uniquely minimizes the cost of plant and storage.
Holding those sizes fixed, two is also the unique cheapest site count. A joint
change to the last row saves 1/4. [Lean proves](../../EnergyLib/Storage/RenewableTwilight.lean)
that 83/4 is the least possible budget across **all** positive site counts,
allocations and storage capacities serving every day order.

## Run the exact calculator

Use Python 3.11 or later at the repository root.

```sh
python3 scripts/renewable_sites.py < docs/research/renewable-sites.json
python3 tests/check_renewable_sites.py
```

Each slot gives demand and generation per unit of plant, in kWh. Days must
have the same positive length. Use nonnegative integers, decimals or quoted
fractions. The five charges are supplied in consistent present-value units.

| Input | Symbol | Charge |
| --- | --- | --- |
| plant_price | p | Per unit of installed plant, positive |
| shared_quadratic | s | Per squared unit of total plant |
| site_quadratic | r | Per squared unit of plant at each individual site |
| storage_price | q | Per kWh of usable battery, positive |
| site_fee | f | Per connected site, including empty connections |

The calculator returns a smallest optimal count, an equal allocation and the
cost of resizing at the neighboring counts. A recurring day with positive
demand and zero yield makes service impossible. With positive demand, zero
fees and positive local quadratic cost, splitting again always improves the
bill. In this case the output gives an unattained infimum and the exact
excess at a specified limiting design split across n sites.

## Why comparing adjacent counts works

For site capacities zᵢ totaling x, a shared battery B and n ≥ 1, the bill is

$$
p x + s x^2 + r \sum_i z_i^2 + q B + f n
= p x + (s+r/n)x^2 + q B + f n + r\sum_i(z_i-x/n)^2.
$$

[Equal splitting](../../EnergyLib/Storage/RenewableSites.lean) attains the minimum at
fixed totals. Positive r makes it unique. For fixed x and B, count n is optimal
exactly when $f n(n-1) \le r x^2 \le f n(n+1)$. Holding the totals fixed can
miss savings, as the example shows.

[Joint optimization](../../EnergyLib/Storage/RenewableJoint.lean) needs the current
count and its positive neighbors, allowing **every feasible pair** of plant and
battery sizes at each. Feasible totals obey linear window inequalities, hence
interpolation preserves service. The term $x^2/n$ is jointly convex for
positive n. For weights u and v summing to one its Jensen gap is

$$
\frac{u v (m x-n y)^2}{n m (u n+v m)}.
$$

A cheaper distant design would interpolate to a cheaper adjacent design.
The proof works even for an infinite family of day types. The calculator
uses a finite menu. It builds the upper envelope of battery requirements,
minimizes a quadratic on each active segment and searches for the first
nonnegative difference in optimized costs by doubling and bisection. The
Python tests compare against direct enumeration of intersections, stationary
points and small counts. The implementation is separate from the Lean proofs.

## When the smallest battery pays

At the minimum battery, on a finite menu, [one tight window](../../EnergyLib/Storage/RenewablePrice.lean)
certifies optimality at fixed n for positive plant. Write D, G and c for
window demand, yield and storage credit. Credit is zero for recurring balance
and one for a single interval, including a midnight crossing. The exact test is

$$
G>0,\qquad D=xG+cB,\qquad c\big(p+2(s+r/n)x\big)\le qG.
$$

If every such window fails, the proof constructs a cheaper design. A feasible
zero plant at the minimum store is already cheapest at that count. For a
global test, also check the two adjacent positive counts after resizing.

## What keeps cost per delivered kWh positive?

For a day with positive total yield let μ be daily demand divided by yield.
Let H be the largest demand in a zero-yield window. Every design pays at least
$p\mu+s\mu^2+qH+f$. With a fixed positive amount E of discounted energy
delivered, divide this bound by E. The model takes E as an input and does
not infer lifetime output from a reliability test.

[The limiting theorem](../../EnergyLib/Storage/RenewableUnitCost.lean) assumes a
finite menu with at least one positive-load day, positive q and nonnegative
s, r and f. Allow the positive linear plant price to fall arbitrarily low
and the site count to grow without bound. Costs per delivered kWh can be made
arbitrarily small **if and only if H, s and f all vanish**. In the sufficient
direction, choose the fixed minimum plant x serving demand with no battery,
set the normalized price to 1/n and split equally. The modeled unit cost is
$(x+r x^2)/(nE)$. No finite-price sourcing assumption follows from this limit.

## Provenance and scope

The [independent copies calculation in Paper II, §3.3](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/The-arithmetic-tensor-curve-December-30-2026/II/paper.tex#L1142-L1172)
separates a common quadratic term from an excess divided by the number of
copies. Here this motivates a stipulated cost model. All energy results use
finite algebra and EnergyLib's service theorems. No arithmetic conjecture
or claim of historical priority is required.

All sites share one yield profile per day type and one ideal lossless store.
The model allows free curtailment, a full initial store, divisible capacities
and unrestricted interconnection. It omits grid bottlenecks, losses, aging,
weather outside the menu and costs beyond the supplied terms. Splitting
sites creates no energy. Prices are hypothetical. Code and documentation
were prepared with AI assistance.

## Reproduce the proof checks

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true tests/RenewableSitesAudit.lean
lake env leanchecker --fresh EnergyLib.Storage.RenewableTwilight
lake env leanchecker --fresh EnergyLib.Storage.RenewableUnitCost
```
