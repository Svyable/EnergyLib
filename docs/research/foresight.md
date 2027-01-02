<!-- SPDX-License-Identifier: CC0-1.0 -->
# How far ahead must an operator see?

[Try Foresight Desk](https://svyable.github.io/EnergyLib/foresight/) · [Lean modules](../../EnergyLib/Dispatch/Foresight) · [Exhaustive check](../../tests/check_foresight.py) · [Bellman client](../../Bridges/ForecastValue.lean)

Operators dispatch with rolling forecasts: look a few hours ahead, act, repeat. This page gives the exact number of hours that is enough, and the exact price of having fewer.

## Two thresholds for one battery

An 8 MWh battery can charge or discharge 2 MWh per hour. Reserve and headroom limits move every hour.

| Task | Hours needed | One fewer |
| --- | ---: | --- |
| **Operate** as well as perfect foresight | 1 ahead | 2 MWh worst-case miss |
| **Certify** a plan by testing rolling windows | 3-step windows | some bad plan passes every window |

Both rows are exact (`eight_two`). Operating is easier than checking, because an operator can wait at 4 MWh and be 2 hours from either limit. A plan that swings from empty to full in 3 hours is impossible, yet every 2-hour piece of it looks fine.

## Model

A quantity $x_t$ must stay in a band $[\ell_t,u_t]\subseteq[0,G]$ that changes each period. It rises by at most $a_t\ge p$ and falls by at most $b_t\ge q$. At time $t$ a policy knows all bands through $t+H$ and the rate limits leading there. It is compared with perfect foresight on every task that perfect foresight can solve, over an infinite horizon.

## Results

**Exact price.** The least worst-case miss of any policy is

$$\max\Bigl(0,\ \tfrac12\bigl(G-(p+q)(H+1)\bigr)\Bigr).$$

`price_isLeast` proves that the explicit policy `best` attains it and that no policy improves it. So $H$ periods match perfect foresight exactly when $G\le(p+q)(H+1)$ (`foresight_enough_iff`). Before that point each extra period is worth exactly $(p+q)/2$ (`price_succ`).

**No escape by randomizing.** Two futures look identical at time zero. One needs full output at $H+1$, the other needs none. Any finite mixture of policies has expected miss at least the price on one of them (`two_futures`, `mixture_miss`).

**Exact certification window.** Testing every window of $W$ steps certifies the whole plan exactly when $G\le p(W+1)$ and $G\le q(W+1)$ (`windows_certify_iff`).

**Operable but not certifiable.** If $p=0$, as for a store that may get no refill, no window length certifies. Finite foresight still operates optimally (`operable_not_certifiable`). A passing rolling study is therefore not evidence that such a plan works.

**Why it works.** The policy tracks two barriers. The lower one covers every visible requirement and the worst that could appear just out of view. The upper one mirrors it. They cannot cross when $(p+q)(H+1)\ge G$ (`barriers_ordered`).

## Who uses it

1. **Generators and batteries** in [`Devices.lean`](../../EnergyLib/Dispatch/Foresight/Devices.lean), through this library's existing one-step ramp, charge, discharge and loss definitions. `battery_foresight_iff` is exact.
2. **Buying forecasts** in [`ForecastValue.lean`](../../Bridges/ForecastValue.lean), compiled separately against MathEconLib's Bellman value function. An operator pays per period of foresight held and per period added, and values the worst-case miss at a fixed penalty. Up to the longest foresight with $(p+q)(N+1)\le G$, the exact Bellman value has three cases. Let the margin be penalty × $(p+q)/2$ − holding cost.

| Margin | Best plan |
| --- | --- |
| at least build cost × (1 − discount) | build to $N$ at once (`value_build`) |
| between zero and that | keep what you have (`value_hold`) |
| negative | drop it all (`value_drop`) |

There is never a reason to build part of the way, because the price falls in equal steps.

## What is new here

Ramp-constrained dispatch with lookahead is well studied. See [*Online Convex Optimization with Ramp Constraints*](https://users.cms.caltech.edu/~adamw/papers/oco-ramp.pdf) for cost competitiveness with lookahead, and [this study of real-time dispatch](https://par.nsf.gov/servlets/purl/10355147) for guaranteed feasibility. The gap test is the discrete one-dimensional form of Lipschitz extension (McShane, Whitney). A targeted search found no statement of the exact price, the factor between operating and certifying, or the impossibility for one-sided rates. That is not a priority claim. Specialist review is welcome.

## Limits

One device or one aggregate, with no network. Forecasts are exact inside the window. Errors there, startup and minimum run times, and running costs are outside the model. The miss is the largest in any period, not a total. The comparison covers only tasks that perfect foresight can solve. Mixtures are finite.

## Recheck

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/ForesightAudit.lean
lake env leanchecker --fresh EnergyLib.Dispatch.Foresight.Devices
python3 tests/check_foresight.py
node --test tests/foresight.test.js
lake env bash Bridges/check-foresight.sh /path/to/matheconlib
```

The Python check solves small games by exhaustive search without using the formula or the policy. The client script pins MathEconLib, audits axioms and confirms that two falsified statements are rejected. Claude assisted with the results, proofs, tests and writing. No independent human review is claimed.
