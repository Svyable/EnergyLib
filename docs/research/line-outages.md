<!-- SPDX-License-Identifier: CC0-1.0 -->
# Where does the power go when a line trips?

[Try Line Trip Desk](https://svyable.github.io/EnergyLib/linetrip/) · [Lean modules](../../EnergyLib/Grid/Kirchhoff) · [Exact checker](../../tests/check_line_outage.py)

The [directed grid](directed-grid.md) library lets a planner choose every line flow. On an AC network the flows follow from bus angles. These modules add that rule in its standard linear form, so the two models can be compared on the same grid.

## A new line that cuts delivery from 10 to 6 MW

A source reaches a load through a middle bus. Both lines on that path can carry 10 MW. Someone adds a direct line rated 4 MW with the same reactance as each old line.

| Model | Most deliverable | What binds |
| --- | ---: | --- |
| Old path, new line open | 10 MW | the old path |
| New line closed, DC power flow | 6 MW | the new line, which takes two thirds |
| New line closed, transport model | 14 MW | both routes, filled at will |

All three limits are exact: see `triangle_open_iff`, `triangle_physical_iff` and `triangle_transport_iff`. Opening the new line restores the 10 MW.

## Model

Lines are labelled, so parallel circuits are allowed. Line $e$ has reactance $x_e>0$ and signed flow $f_e$. A flow is physical if one set of bus angles satisfies $x_e f_e=\theta_{\mathrm{from}}-\theta_{\mathrm{to}}$ on every line. Its energy is $\mathcal E(f)=\sum_e x_e f_e^2$.

**One physical flow per schedule.** Every schedule $g$ has exactly one physical flow $f$ with the same bus injections, and

$$\mathcal E(g)=\mathcal E(f)+\mathcal E(g-f).$$

The last term is the energy of the loop flow that the schedule assumed and physics will not supply. See `existsUnique_physical` and `energy_split`.

## One number per line

Send one unit from a line's start bus to its end bus. Let $\rho_e$ be the part that stays on the line, and call $1-\rho_e$ its **redundancy**.

- It is zero exactly when the line is a bridge (`share_eq_one_iff`).
- If it is positive, the flow after the trip has a closed form, and no other flow keeps the injections and the angle law on the surviving lines (`outage_iff`).
- The trip raises energy by exactly $x_e f_e^2/(1-\rho_e)$ (`outage_energy`).

## The total is fixed

On a connected grid with $n$ buses and $m$ lines,

$$\sum_e(1-\rho_e)=m-n+1$$

for **every** choice of positive reactances (`redundancy_budget`). Series compensation or other reactance changes move redundancy between lines. Only another line, or one fewer bus, raises the total.

If no line is a bridge, some line therefore has multiplier $1/(1-\rho_e)\ge m/(m-n+1)$. Equal parallel circuits attain this bound (`exists_outage_stress`, `parallel_redundancy`). A multiplier applies to a line's own energy, so a lightly loaded line with low redundancy can still matter less than a heavily loaded one.

## What is classical, and what came from where

The mathematics is classical: Kirchhoff's laws, Thomson's least-energy principle, line outage distribution factors, and Foster's theorem (R. M. Foster, 1949) for the sum rule. A new line lowering transfer capability is also well known in power economics. The contribution here is a connected, reusable Lean development with exact examples.

The direction was prompted by OpenAI's preprint series [*The arithmetic tensor curve*](https://github.com/openai/math/tree/main/preprints/The-arithmetic-tensor-curve-December-30-2026) (December 2026). **No result from that series is used or assumed.** Its main claims concern number theory and say nothing about power grids. Three patterns have finite counterparts here:

| Paper | Pattern there | Finite version here |
| --- | --- | --- |
| XIV | A cup product of harmonic forms recovers a height pairing | Pairing line flows recovers injection times angle (`sum_mul_drop`, `reciprocity`) |
| XVI.C | A graph Laplacian weighted by reciprocal edge lengths has the constants as kernel | Angles are fixed up to a constant on a connected grid (`finrank_physicalSpace`) |
| XVIII | Orthogonal components whose squared norms add to a fixed total | Orthogonal energy split and a fixed redundancy total (`energy_split`, `redundancy_budget`) |

The counterparts are analogies chosen by the author of this page. The proofs stand on Mathlib alone.

## Limits

Linear DC power flow: flat voltage, small angle differences, no reactive power, and no losses in the flow equations. Injections stay fixed after a trip. Transient stability, protection and multi-line outages are not modelled. `servable_after_trip_iff` tests flow balance before line limits. Energy tracks resistive loss only if all lines share one R/X ratio. This is not an operating tool.

## Recheck

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/KirchhoffAudit.lean
lake env leanchecker --fresh EnergyLib.Grid.Kirchhoff.Examples
python3 tests/check_line_outage.py
node --test tests/linetrip.test.js
```

The Python check re-solves every outage from the reduced grid in exact fractions and compares it with the closed form. Claude assisted with proofs, tests and writing. No independent human review is claimed.
