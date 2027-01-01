#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Choose indivisible projects under several budgets and prove how good the choice is.

  python3 scripts/price_certificate.py < docs/research/price-certificate.json

Input: {"values": [...], "costs": [[...] per budget], "budgets": [...]} with integers or strings
such as "7/2". Output: projects to do, their value, a price per budget, and a bound that no
affordable set can beat. All arithmetic is exact. The linear program is solved by the simplex
method with Bland's rule; `check` adds up the certificate without trusting the solver.
"""
from fractions import Fraction as F
import json
import sys


class OutOfDomain(ValueError):
    pass


def exact(x):
    if isinstance(x, bool) or not isinstance(x, (int, str, F)):
        raise OutOfDomain("use integers or strings such as 7/2, not floats")
    try:
        return F(x)
    except (ValueError, ZeroDivisionError):
        raise OutOfDomain(f"not a number: {x!r}") from None


def read(values, costs, budgets):
    values = [exact(x) for x in values]
    costs = [[exact(x) for x in row] for row in costs]
    budgets = [exact(x) for x in budgets]
    if not budgets or len(costs) != len(budgets) or any(len(r) != len(values) for r in costs):
        raise OutOfDomain("need one cost row per budget and one entry per project")
    if any(x < 0 for r in costs for x in r) or any(x < 0 for x in budgets):
        raise OutOfDomain("costs and budgets must be nonnegative")
    return values, costs, budgets


def price_bound(values, costs, budgets, prices):
    return sum(y * b for y, b in zip(prices, budgets)) + sum(
        max(F(0), v - sum(y * r[i] for y, r in zip(prices, costs))) for i, v in enumerate(values))


def check(values, costs, budgets, chosen, prices):
    """Value of the chosen set and the bound the prices prove, or an error."""
    values, costs, budgets = read(values, costs, budgets)
    prices = [exact(y) for y in prices]
    if len(prices) != len(budgets) or any(y < 0 for y in prices):
        raise OutOfDomain("need one nonnegative price per budget")
    if len(set(chosen)) != len(chosen) or not set(chosen) <= set(range(len(values))):
        raise OutOfDomain("unknown or repeated project")
    if any(sum(r[i] for i in chosen) > b for r, b in zip(costs, budgets)):
        raise OutOfDomain("the chosen projects exceed a budget")
    return sum((values[i] for i in chosen), F(0)), price_bound(values, costs, budgets, prices)


def solve(values, costs, budgets):
    """A basic optimal choice of shares and optimal prices."""
    values, costs, budgets = read(values, costs, budgets)
    n, m = len(values), len(budgets)
    rows = [r + [F(int(j == k)) for j in range(m + n)] + [b]
            for k, (r, b) in enumerate(zip(costs, budgets))]
    rows += [[F(int(j == i)) for j in range(n)] + [F(int(j == m + i)) for j in range(m + n)] + [F(1)]
             for i in range(n)]
    top = [-v for v in values] + [F(0)] * (m + n + 1)
    basis = list(range(n, n + m + n))
    while True:
        col = next((j for j in range(n + m + n) if top[j] < 0), None)
        if col is None:
            break
        _, _, p = min((rows[i][-1] / rows[i][col], basis[i], i)
                      for i in range(m + n) if rows[i][col] > 0)
        pivot = rows[p][col]
        rows[p] = [x / pivot for x in rows[p]]
        for i in range(m + n):
            if i != p and rows[i][col]:
                f = rows[i][col]
                rows[i] = [x - f * y for x, y in zip(rows[i], rows[p])]
        f = top[col]
        top = [x - f * y for x, y in zip(top, rows[p])]
        basis[p] = col
    shares = [F(0)] * n
    for i, j in enumerate(basis):
        if j < n:
            shares[j] = rows[i][-1]
    return shares, top[n:n + m]


def certificate(values, costs, budgets):
    """Do the fully done projects, then add any that still fit, best value first."""
    shares, prices = solve(values, costs, budgets)
    values, costs, budgets = read(values, costs, budgets)
    chosen = [i for i, x in enumerate(shares) if x == 1]
    left = [b - sum(r[i] for i in chosen) for r, b in zip(costs, budgets)]
    for i in sorted(range(len(values)), key=lambda i: -values[i]):
        if i not in chosen and values[i] > 0 and all(r[i] <= b for r, b in zip(costs, left)):
            chosen.append(i)
            left = [b - r[i] for r, b in zip(costs, left)]
    return sorted(chosen), prices


if __name__ == "__main__":
    try:
        d = json.load(sys.stdin)
        args = d["values"], d["costs"], d["budgets"]
        chosen, prices = certificate(*args)
        value, bound = check(*args, chosen, prices)
    except (OutOfDomain, KeyError, TypeError, json.JSONDecodeError) as e:
        sys.exit(f"refused: {e}")
    print(json.dumps({"projects": chosen, "value": str(value), "prices": [str(y) for y in prices],
                      "no_affordable_set_beats": str(bound), "loss_at_most": str(bound - value)}))
