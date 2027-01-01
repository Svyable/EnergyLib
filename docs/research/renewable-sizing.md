<!-- SPDX-License-Identifier: CC0-1.0 -->
# When do more panels stop saving battery capacity?

[Try the interactive example](https://svyable.github.io/EnergyLib/storage-floor/)

Consider two possible three-slot days. Demand is 1 kWh per slot. A unit of plant
offers (3, 1, 0) kWh on the first day type and (0, 1, 3) on the second. Any
sequence of the two is allowed, including repeating one indefinitely. Start full,
serve demand, and discard any surplus that does not fit. No energy is bought.

**Two consecutive dark slots force 2 kWh of usable storage, however large the
plant.** The two neighboring dim slots matter too. Together those four slots
need 4 kWh, and the plant offers only twice its size across them.

Write x for installed size and B for usable kWh above the reserve. The exact
conditions from [twilight_iff](../../EnergyLib/Storage/RenewableExample.lean)
are 4x ≥ 3, B ≥ 2 and 2x + B ≥ 4, with x nonnegative.

| Plant size | Least usable battery | Cost at one unit per plant unit and one per kWh |
| ---: | ---: | ---: |
| 3/4 | 5/2 | 13/4 |
| 7/8 | 9/4 | 25/8 |
| 1 | 2 | 3 |
| 2 | 2 | 4 |

Those prices are illustrative. In this example the unique cheapest design at
these prices has x = 1 and B = 2. Raising the size from 3/4 to 1 saves half a
kWh of storage. Doubling it again saves nothing.

## General result

Choose a finite nonempty menu of paired demand and per-unit yield profiles of
the same positive length. Values are nonnegative real energies per slot. For
each of the following tests write D for demand, G for yield per unit and c for
the number of times the usable store can contribute.

| Test | c |
| --- | ---: |
| A whole day that can repeat forever | 0 |
| A consecutive interval within a day | 1 |
| A suffix of one day and prefix of the next, over all ordered pairs | 1 |

[RenewableSizing](../../EnergyLib/Storage/RenewableSizing.lean) proves that the
constraints D ≤ xG + cB are necessary and sufficient for service on every
infinite order. Necessity allows a separate plan for every future sequence.
Sufficiency follows from the full-start feedback rule in
[SwitchingDays](../../EnergyLib/Storage/SwitchingDays.lean). There is no
midnight reset. A whole intervening day cannot increase a deficit once each
day passes the balance condition.

For G = 0, check D ≤ cB directly. A recurring day with no yield and positive
demand makes service impossible, even with arbitrarily large finite storage.
Otherwise the largest demand on a zero-yield interval gives the exact battery
floor, with zero included as a candidate. For a store at least this large,

$$
x_{\min}(B)=\max\left(\{0\}\cup
\left\{\frac{D-cB}{G}:G>0\right\}\right).
$$

[RenewableSaturation](../../EnergyLib/Storage/RenewableSaturation.lean)
proves that this minimum is attained, including at the battery floor. The
theorem `morePlant_saves_storage_iff` starts from any feasible design. For
**every** larger plant size, a strictly smaller battery is feasible exactly
when the original battery exceeds the dark floor. Each positive-yield window
strictly improves, every dark window already has slack above the floor, and
the menu is finite. The result establishes a strict improvement without a
uniform lower bound on its size. Continuous plant sizes and storage matter.

The [power-limited extension](lossy-floor.md) gives the sharp storage floor
for a constant load with separate charge and discharge efficiencies.

## Why testing a finite menu is a real assumption

The Lean counterexample `faintYield_storage_iff` allows a first slot with any
strictly positive yield, followed by a second slot yielding 2. Demand is 1
in each slot. Every slot produces something, yet every finite plant of size
at least 1 needs exactly 1 kWh of storage. For any proposed smaller store
the first slot can be dim enough to defeat it. Counting only exact zeros
can understate storage needs for a continuously varying weather family.

## Run an exact example

From the repository root, use Python 3.11 or later.

```sh
python3 scripts/renewable_sizing.py <<'JSON'
{"storage":"5/2","days":[[[1,3],[1,1],[1,0]],[[1,0],[1,1],[1,3]]]}
JSON
python3 tests/check_renewable_sizing.py --all-scales
```

Each slot contains [demand, per-unit yield]. Storage is usable kWh above
reserve. The calculator returns the minimum plant, the storage floor, and
the first plant size attaining that floor, with binding windows. The example
returns 3/4, 2 and 1 respectively. Window IDs are zero-based. A balance
ID gives a day. A within-day ID gives the day, start and exclusive end. A
midnight ID gives the first day and start, then the next day and exclusive end.
A minimum of zero can have a null witness. All numbers are exact rationals.
The calculation scans a quadratic number of ordered day pairs and boundary
pairs. It is meant for small menus.

The Python checker independently explores reachable sets of stored energy for
short integer profiles. It makes no assumption about which refill policy to
use. Its finite tests cover the implementation, separately from Lean.

## Reproduce the proofs

```sh
lake update
lake exe cache get
lake build EnergyLib
lake env lean -DwarningAsError=true tests/RenewableSizingAudit.lean
for m in RenewableSizing RenewableSaturation RenewableExample; do
  lake env leanchecker --fresh "EnergyLib.Storage.$m" || exit 1
done
```

## Limits

This model uses an ideal lossless store, free curtailment, a free initial
level and checks at slot boundaries. Generation is proportional to installed
size. The model has no rate limits, leakage, grid bottlenecks, aging, forecast
probabilities, site data, financing or maintenance costs. It cannot certify
hardware or guarantee coverage outside the menu. It accounts for incoming
renewable energy explicitly. No claim of energy creation or zero total cost
follows. The example is synthetic. Code and documentation are AI-assisted.
