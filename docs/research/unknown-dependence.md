<!-- SPDX-License-Identifier: CC0-1.0 -->
# How often could wind and solar fail together?

[Try Dependence Desk](https://svyable.github.io/EnergyLib/dependence/) · [Lean modules](../../EnergyLib/Reliability/Dependence) · [MathEconLib client](../../Bridges/WindSolar.lean) · [Exact check](../../tests/check_dependence.py)

Records often describe wind and solar separately. Many studies then treat them as independent. This page gives the exact range of risk that the same records allow, and the exact price of that assumption.

## Same records, reserve 0 or 12

Wind and solar each take 100 equally likely levels, 0 to 99 GW. Demand is 13 GW and the tolerance is 1%.

| System | Chance of falling short | Least reserve |
| --- | ---: | ---: |
| Independent | 0.91% | 0 GW |
| Another joint law with the same records | at least 2% until reserve reaches 12 | 12 GW |

Both reserves are exact (`same_marginals_zero_or_twelve`).

## The square-root rule

Let $p$ be the shortfall probability under independence. For every joint law with the same marginals,

$$P(\text{shortfall})\le\sqrt{2p}.$$

To guarantee $\varepsilon$ under any dependence, it is enough that an independent study shows $\varepsilon^2/2$ (`robust_of_independent`). The factor 2 cannot be lowered (`two_is_sharp`). In absolute terms independence hides at most one half, and no smaller bound holds (`hidden_le_half`, `half_is_sharp`).

## The exact range

Write $a,b$ for the wind and solar masses and $w,s$ for their outputs. Falling short means $w_i+s_j<D$. Meeting demand exactly is not a shortfall.

**Probability.** The largest value over all joint laws is

$$\min\Bigl(1,\ \min_i\bigl[P(W<w_i)+P(w_i+S<D)\bigr]\Bigr),$$

and an explicit joint law attains it (`worst_isGreatest`). The smallest value follows from the complement and is attained too (`best_isLeast`). So a tolerance $\varepsilon<1$ holds for every dependence exactly when **one** wind level passes the test (`robust_iff`).

**Expected shortage.** The largest value equals the best way to split demand between the sources and size each alone (`shortage_duality`):

$$\min_t\ \bigl(E[(t-W)^+]+E[(D-t-S)^+]\bigr).$$

The least expected shortage over joint laws is not treated here.

**Recorded regimes.** If marginals are known in each regime, such as night and day, the exact range is the weighted average of the regime ranges (`regime_isGreatest`, `regime_isLeast`). A regime with constant solar adds no doubt (`constant_source`). In one example the range shrinks from 5–50% to 5–10% (`regime_example`).

## The hypothesis that matters

The results need the event to be **downward**: lower output never ends a shortfall. Drop that and no rule based on $p$ can work. The event "both sources at the same level" has probability $1/n$ under independence, yet another joint law gives it probability 1 (`diagonal_independent`, `diagonal_coupled`).

## Who uses it

- **EnergyLib's own adequacy scores.** `lossOfLoad_robust_iff` and `riskBudget_robust_iff` turn the library's loss-of-load weight and risk budget into one-line tests that cover every dependence.
- **MathEconLib laws.** `Bridges/WindSolar.lean` states the range for `FinDist` laws with matching pushforwards. It also covers estimated marginals: if they are off by total variation $\delta$ and $\eta$, the worst case moves by at most $\delta+\eta$ (`worst_loss_estimated`). The check script withdraws two MathEconLib theorems in turn, confirms that the client fails, and restores them.

## What is classical

The sharp bounds on the distribution of a sum are due to Makarov (1981) and Rüschendorf (1982). [This paper](https://arxiv.org/abs/2405.08806) gives a careful account of when they are attained. The comonotone extreme for expected shortage goes back to Hoeffding and Fréchet, and averaging over regimes is elementary. A targeted search found no statement of the square-root rule or its sharp constant. That is not a priority claim. Specialist review is welcome.

## Limits

Two sources, finite distributions, known demand, one period. No storage, network, outages, forecast error or chronology. The worst case is possible given the records. It is not a forecast. Example records on the page are made up.

## Recheck

```sh
lake build EnergyLib
lake env lean -DwarningAsError=true tests/DependenceAudit.lean
lake env leanchecker --fresh EnergyLib.Reliability.Dependence.Adequacy
python3 tests/check_dependence.py
node --test tests/dependence.test.js
lake env bash Bridges/check-windsolar.sh /path/to/matheconlib
```

The Python check tries every pairing of equal probability units in 1,503 small systems, with exact fractions. Claude assisted with the results, proofs, tests and writing. No independent human review is claimed.
