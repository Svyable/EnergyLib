<!-- SPDX-License-Identifier: CC0-1.0 -->
# Is this list of projects good enough?

A utility has more projects than it can pay for. Each is done or not done, and together they must fit several budgets at once, such as capital, crew weeks and outage days. Finding the best list is hard in general. Checking that a given list is close to the best one need not be: put a price on each budget and add up. Prepared with Claude assistance.

[Lean proof](../../EnergyLib/Planning/PriceCertificate.lean) · [Exact calculator](../../scripts/price_certificate.py) · [Independent check](../../tests/price_certificate.py)

## The certificate

Project i is worth v(i) and takes c(k,i) from budget b(k). For any prices y(k) ≥ 0, no affordable list is worth more than

Σₖ y(k)·b(k) + Σᵢ max(0, v(i) − Σₖ y(k)·c(k,i)).

Anyone can check this by hand or in a spreadsheet, without trusting the software that chose the list or the prices.

## Statement

There are m budgets, costs and budgets are nonnegative, and no project is worth more than V > 0.

* `value_le_priceBound`. The formula above bounds every affordable list.
* `exists_certificate`. Some affordable list and some prices prove that the list loses **less than m·V**. The number of projects does not enter, so for a long list of small projects the loss is a small share of the total.
* `certificate_constant_iff`. A guarantee of the form "less than c·V" holds for all finite lists **exactly when** c ≥ m.
* `unlocking_has_no_constant`. Nonnegative costs are needed. If one project can free room for n others, then already with two budgets every certificate can leave a gap of n/2 or more.
* `exists_portfolio`. The same guarantee for `Planning.investmentFeasible`, the library's own portfolio condition.

## Worked example

`retrofit_example`: six retrofits, values in thousands of dollars a year.

| | 0 | 1 | 2 | 3 | 4 | 5 | Budget | Price |
|---|---|---|---|---|---|---|---|---|
| Value | 10 | 20 | 5 | 15 | 4 | 13 | | |
| Capital, $10,000 | 2 | 5 | 4 | 6 | 6 | 5 | 19 | 1/2 |
| Crew weeks | 9 | 1 | 7 | 9 | 1 | 2 | 21 | 1 |

Retrofits 0, 1, 3 and 5 use 18 of capital and all 21 crew weeks, and are worth 58. The prices give 9.5 + 21 = 30.5 for the budgets, and retrofits 1, 3, 4 and 5 are worth 16.5, 3, 0 and 8.5 beyond the price of their inputs. The bound is 58.5. Values are whole numbers, so 58 is the best possible.

## Use it on your own list

```sh
python3 scripts/price_certificate.py < docs/research/price-certificate.json
```

It returns the projects, their value, the prices and the proven bound in exact fractions, and refuses floats, negative costs and mismatched tables. `check` in the same file verifies a list and prices that came from anywhere else. The simplex method in it is meant for small tables.

## What is classical and what is added

A linear program has a solution with at most one fractional entry per constraint (Dantzig). Dropping those entries loses at most m times the largest value: see Lemma 3 and Corollary 4 of D. Pritchard, [arXiv:1005.3324](https://arxiv.org/abs/1005.3324), who uses it as a known step, and the earlier scheme of Frieze and Clarke cited there. The prices are linear programming duality, proved here from Mathlib's separation theorem. This module adds the checked combination, the exact constant as an equivalence and the example with a negative cost. I did not find a Lean proof of this rounding bound in a short search, which is not a claim of priority. MOL-E052 in `original-energy-molecules-100.md` proposes a related result for one budget.

## Limits

* Values and costs are known numbers, and values add up. Projects that need, exclude or strengthen each other are outside the model.
* The guarantee is m·V in the worst case. It says little when one project is worth a large share of the total. The bound computed for a given list is often much tighter.
* The proof gives a list and prices. It makes no claim about running time.
* No claim about engineering merit, safety or how values were estimated.

## Reproduction

```sh
lake update
lake exe cache get
lake build EnergyLib.Planning.PriceCertificate
lake env bash tests/check-price-certificate.sh
python3 -I tests/price_certificate.py
```

The script breaks nine statements on purpose and requires each to fail, audits the axioms of all 21 declarations and replays the module with all its imports in a fresh kernel.
