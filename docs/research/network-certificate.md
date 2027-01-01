<!-- SPDX-License-Identifier: CC0-1.0 -->
# A checkable price for an expansion plan

[Lean proof](../../EnergyLib/Planning/NetworkCertificate.lean) · [Worked proof](../../EnergyLib/Planning/NetworkExample.lean) · [Rational checker](../../scripts/network_certificate.py)

A proposed build and dispatch give an upper bound. A price for each energy
balance and each engineering limit gives a lower bound. A matching pair
certifies the global minimum, even if the solver that proposed it is untrusted.

## What to supply

Use one consistent horizon and cost unit. Let x denote installed capacities
and f operating activities. Give the checker nonnegative x, f, balance
prices p and limit prices q, together with the following sparse lists.
Each entry is a row key, column key and signed rational coefficient.
Repeated keys add.

| List | Rows | Columns | Example |
|---|---|---|---|
| net (M) | Balance | Activity | Sending one unit debits 1 at source and credits η at sink |
| use (U) | Limit | Activity | Earlier throughput consumes future capacity |
| rating (R) | Limit | Asset | A failed line contributes zero available rating |

The primal checks are M f ≥ demand and U f ≤ R x. The price checks are
Rᵀ q ≤ capital and Mᵀ p ≤ operating + Uᵀ q. All components are checked.
The exact gap is the sum of four nonnegative slack bills, proved in
`gap_identity`. Even with a gap, `savings_le` bounds how much any
feasible redesign could save.

## Encoding a physical network

* Give each region and observed history a balance. Share one investment
  column across time and scenarios. Use one decision per common history.
  Branches are alternatives, so a parent's retained stock is credited to
  each child separately. Weight operating costs once by history probability.
* Make charge, stored stock and discharge separate activities. Charge
  conversion, standing retention and discharge conversion each apply once.
  Initial energy must be supplied explicitly. Add terminal requirements
  to prevent borrowing from the following horizon.
* To model linear fade at a history, charge the rating row for occupied
  stock plus lost capacity from throughput on that history's ancestor
  path. Use the same build column. Separate operating charges can cover
  maintenance. Avoid counting replacement costs twice.
* For rising line losses use multiple activities with a shared sending
  rating and individual high-efficiency band limits. With free spill
  and equal tolls, moving flow into an available higher-efficiency band
  weakly improves delivery. This is a piecewise linear approximation.
* Validate the incidence data, topology, history weights, dimensions,
  efficiencies and units before certification. The theorem checks the
  supplied linear model. It cannot detect omitted balances, forecast
  errors, AC violations or a physically invalid scenario tree. It does
  not model integer build decisions or nonlinear aging.

## Reproduce

Run `python3 scripts/network_certificate.py` with standard Python 3.
The synthetic ring has two neighbors per generator, 97% and 93% delivery
bands, 90% charge and discharge efficiency, 99% or 98% retention and a
standby unit unavailable on one branch. Each charged kWh removes 0.00009
kWh of capacity. One more kWh of battery than needed gives a positive
cost gap of two. Seven corruptions must fail.

| Regions | Investments | Activities | Coefficient products |
|---:|---:|---:|---:|
| 82 | 205 | 410 | 3,034 |
| 820 | 2,050 | 4,100 | 30,340 |
| 8,200 | 20,500 | 41,000 | 303,400 |

The proof of `scan_optimal` counts two coefficient products per entry.
The dictionary implementation performs these products in a single pass
over each list plus vector scans. This excludes solver time, index lookup
cost and rational bit growth. The Python code and generated instances
are separate regression checks. The two-region example is proved
directly in Lean. Use `lake build EnergyLib` and
`lake env leanchecker -v --fresh EnergyLib.Planning.NetworkExample`.
