<!-- SPDX-License-Identifier: CC0-1.0 -->
# How much of a steady load can run on surplus generation?

Suppose existing customers have been served. A meter reports how much renewable
power would otherwise go unused. How much additional constant load can be served
without imports, in **every** ordering of the supplied profiles?

## A bottleneck that more generation cannot fix

Consider two hypothetical two-hour profiles, early `[6, 0]` and late `[0, 6]` kW.
The store has 3 usable kWh, a 4 kW charger, a 3 kW discharge limit, 50% charging
efficiency and 100% discharge efficiency. The low charge efficiency makes the
arithmetic visible. Neither profile is field data.

| Allowed orders or upgrade | Firm kW | What sets the limit |
| --- | ---: | --- |
| Early only, repeated | 2 | Bright hour serves 2 and stores 2 |
| Late only, repeated | 2 | Same cycle with the initial level adjusted |
| Any order | 1.5 | Early followed by late has two consecutive dark hours |
| Any order, even with double the pulse | 1.5 | The same two hours still share 3 kWh |
| Any order, original pulse and 4 usable kWh | 2 | Charge rating and daily balance both bind |

At 1.5 kW the switch is feasible. Starting full, serve the first bright hour
directly and spill the rest. The next two hours take the stock from 3 to 1.5
to 0. A 6 kW pulse can serve 1.5, send 4 to the charger and spill 0.5. That
stores 2 kWh. The theorem covers *every* continuation, including more changes
of order. Any higher constant load would require more than 3 kWh during the
same two dark hours.

## Exact test for a menu of profiles

Use one-hour slots, a nonempty menu of equal positive length and nonnegative
available powers. Let the candidate load be L, usable energy C, charge and
discharge ratings I and O, and efficiencies ηc and ηd in (0,1]. The best
unclipped stock change for available power g is

```text
f(g,L) = ηc min(I, max(0,g−L)) − max(0,L−g)/ηd .
```

Serve load immediately, discharge any shortfall, and charge only as much as
fits. At each boundary the state updates to min(C, current stock + f).
Starting full, this rule works whenever any plan works, even one that chooses
its own starting level, sees the future and can charge and discharge together.

For a finite menu, `firm_capacity_iff` gives an exact test.

1. L is nonnegative and L ≤ g + O in every slot.
2. Each profile has nonnegative total f. Otherwise repeating it drains any store.
3. The worst within-profile deficit fits in C.
4. The largest suffix deficit plus the largest prefix deficit fits in C. The
   two can come from different profiles. Empty segments have deficit zero.

Deficit means the negative of the sum of f on a segment. The last two tests
are EnergyLib's existing `switchingDrawdown`. Once complete intermediate days
are nonnegative, they cannot increase the worst deficit. Only three maxima
are needed in one pass, without enumerating all ordered pairs.

`optimal` proves that achievable loads form a closed interval from zero to
an attained maximum, even for a nonempty infinite menu. `Firm.energy_le`
bounds output over a day by that profile's available energy. The optional
choice to start full cannot finance an enduring deficit. `nonpassive_control`
shows why the upper bounds on conversion efficiency matter.

## A linear program for joint planning

[SurplusLP](../../EnergyLib/Storage/SurplusLP.lean) gives a second option when generation
or equipment ratings are themselves decisions. Fix the efficiencies. Maximize L
subject to the power test above and one common starting level z. For each profile
use boundary variables x between 0 and C, with x(0) = z and x(end) ≥ z. In each
hour write Δ = x(next) − x(now) and impose just three inequalities.

```text
Δ ≤ ηc I
Δ ≤ ηc (g − L)
ηd Δ ≤ g − L
```

The number of inequalities grows linearly with the number of input slots.
There are no binary charging modes or pairs of days. These x values are stock
lower bounds. Run the direct-first rule to obtain a physical dispatch.
`common_boundary_iff` shows why one z suffices. Choose the largest prefix
deficit of any profile. Every profile can start there, survive and restore
at least that level. Conversely, two such plans can be joined at any switch
without a shortage. `firm_linear_iff` proves both directions.

## Choosing upgrades for an early or late pulse

For pulse G and round-trip fraction ρ = ηc ηd, `split_firm_iff` gives

```text
Lmax = min(O, C ηd / 2, ρ I, G ρ / (1 + ρ)).
```

For a target L, the least sufficient ratings are G = L + L/ρ, C = 2L/ηd,
I = L/ρ and O = L. Keep the larger of the installed and required values for
each component. `least_upgrade` proves this retrofit works and every feasible
upgrade is at least this large in each coordinate. `least_upgrade_cost` proves
it minimizes any cost nondecreasing in the four coordinates, with fixed
efficiencies and continuously selectable ratings. For 2 kW in the example,
the least retrofit keeps the 6 kW pulse, 4 kW input and 3 kW output, and raises
usable energy from 3 to 4 kWh.

## Reproduce

From the repository root, with the pinned Lean and Mathlib dependencies installed,

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/FirmSurplusAudit.lean
lake env leanchecker --fresh EnergyLib
python3 scripts/test_firm_surplus.py -v
python3 scripts/firm_surplus.py --day 6 0 --day 0 6 --capacity 3 --input 4 \
  --output 3 --charge 1/2 --discharge 1
```

The calculator reports `3/2` kW and the switching windows `[[0,1,2],[1,0,1]]`.
Indices are zero-based triples of profile, first slot and exclusive end.
Pass decimals or fractions as strings. Each candidate test scans all slots.
Between the breakpoints g−I and g, every fixed window has affine slack as
a function of load. The solver locates the last feasible breakpoint and
intersects a violated window with zero slack until the upper bound is feasible.
The Python implementation is separate from Lean. Its small exhaustive tests
explore reachable stocks at profile boundaries and test a strictly higher load.

## Limits and provenance

Zero imports means no purchased energy in the model. It says nothing about
acquisition, maintenance, degradation, lost export revenue or delivered price.
The initial stock may need advance charging. There is no idle loss, network,
ramping, sub-hour dynamics, weather inference or battery safety model.
An omitted low-generation profile can invalidate the guarantee. This is a
planning certificate for supplied data.

The Lean sources reuse [StorageOperations](../../EnergyLib/Foundations/StorageOperations.lean)
and [SwitchingDays](../../EnergyLib/Storage/SwitchingDays.lean) through
[FirmSurplus](../../EnergyLib/Storage/FirmSurplus.lean) and
[SplitSurplus](../../EnergyLib/Storage/SplitSurplus.lean).
OpenAI Codex assisted with implementation and tests. No independent human
review is claimed.
