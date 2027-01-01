<!-- SPDX-License-Identifier: CC0-1.0 -->
# How much storage survives a charge limit?

A 1 kW load needs 1 kWh every hour. Suppose both conversion efficiencies
are 1/2. With 2 kW of charger input, even unlimited sunlight adds at most
1 kWh to storage in an hour. A dark hour draws 2 stored kWh through the
1 kW discharge converter.

Take any ordering of these two six-hour blocks. Each 1 is a kW available
from a unit of plant. All inputs here are synthetic.

| Block | Per-unit yield | Best change in stored kWh |
| --- | --- | --- |
| A | 1, 1, 1, 0, 1, 0 | +1, +1, +1, −2, +1, −2 |
| B | 0, 1, 0, 1, 1, 1 | −2, +1, −2, +1, +1, +1 |

**Exactly 6 kWh are needed.** The last three hours of A and first three
of B cost 8 kWh of withdrawals with only 2 kWh of possible recharge.
Counting only the longest uninterrupted dark stretch gives just 4 kWh.
Both blocks balance. Size 3 serves one unit directly and feeds two to the
charger in each lit hour, so it attains the best increments. The Lean theorem
`interrupted_six` proves the exact capacity equivalence over real sizes.

## The general test

Fix a positive number of one-hour slots, a finite nonempty menu, a constant
load L ≥ 0, nonnegative grid-side charge and discharge ratings P and Q,
and efficiencies 0 < ηc, ηd ≤ 1. A plant with nonnegative real size x
offers x times the nonnegative yield in each slot. The menu can switch in
any order forever. There is no midnight reset.

Form a signed profile for each day. Put ηc P on each positive-yield slot and
−L/ηd on every zero-yield slot.

1. If any slot is dark, require Q ≥ L. With no dark slots this test is vacuous.
2. Require each signed daily sum to be nonnegative. Otherwise a repeated
   day eventually exhausts every finite battery.
3. The least usable capacity is the largest deficit of an interval inside
   one block or a suffix and prefix across two ordered blocks. Include zero.

[LossyFloor.lean](../../EnergyLib/Storage/LossyFloor.lean) proves necessity
and sufficiency in `lossy_floor_iff` and attainment in `lossy_floor_isLeast`.

For varying loads, `profile_floor_iff` allows the hourly demand to depend on
the same day type as generation. Replace L by the demand in the relevant
slot in each test and in the plant size bound. On the bus, subtract demand
from available generation. A negative result requires discharge. The zero
additional load in the Lean statement reflects this bookkeeping.

The bus can spill energy and choose charge and discharge simultaneously.
The proof uses [FirmSurplus](../../EnergyLib/Storage/FirmSurplus.lean)
and [RenewableSizing](../../EnergyLib/Storage/RenewableSizing.lean).

The key is to keep every dispatch unchanged when clipping its supply to
L + P. A feasible dispatch can never need more. The maximum of (L + P)/g
over the positive yields g, with zero included, reaches this cap everywhere
it is useful. It is a sufficient finite size. It can exceed the least size
attaining the floor. The capacity bound is sharp.

## Checks and limits

```sh
lake build EnergyLib.Storage.LossyFloor
lake env lean -DwarningAsError=true tests/LossyFloorAudit.lean
lake env leanchecker -v --fresh EnergyLib.Storage.LossyFloor
python3 tests/check_lossy_floor.py
```

The Python control intersects the charge and discharge bounds with the bus
inequality, then explores reachable battery levels with exact fractions. It
also tests zero load, zero ratings, a fully lit menu, failed daily balance
and a change in the charge rating. The software and sample are AI-assisted.
No idle losses, rate changes within a slot, external purchases, network
constraints, empirical forecasts, degradation or hardware guarantees are
modeled. This theorem requires incoming generation.
