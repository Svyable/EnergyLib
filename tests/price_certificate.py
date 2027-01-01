#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for EnergyLib.Planning.PriceCertificate (standard library only).

Every affordable set is enumerated, so the best value does not come from the solver or the proof.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import json
import random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
from price_certificate import OutOfDomain, certificate, check, price_bound, solve


def best(values, costs, budgets):
    n = len(values)
    return max(sum(v for v, t in zip(values, z) if t) for z in product((0, 1), repeat=n)
               if all(sum(c for c, t in zip(r, z) if t) <= b for r, b in zip(costs, budgets)))


rng = random.Random(20270101)
runs = exact = 0
widest = F(0)
for m, n, count in ((1, 9, 250), (2, 9, 250), (3, 9, 200), (4, 8, 100)):
    for _ in range(count):
        values = [rng.randint(-2, 12) for _ in range(n)]
        costs = [[rng.randint(0, 9) for _ in range(n)] for _ in range(m)]
        budgets = [rng.randint(0, 25) for _ in range(m)]
        V = max(1, max(values))
        shares, prices = solve(values, costs, budgets)
        assert sum(0 < x < 1 for x in shares) <= m
        down = [i for i, x in enumerate(shares) if x == 1]
        value, bound = check(values, costs, budgets, down, prices)
        opt = best(values, costs, budgets)
        assert value <= opt <= bound == sum(v * x for v, x in zip(values, shares))
        assert bound < value + m * V
        chosen, prices = certificate(values, costs, budgets)
        value, bound = check(values, costs, budgets, chosen, prices)
        assert value <= opt <= bound < value + m * V
        exact += value == opt
        widest = max(widest, (bound - opt) / (m * V))
        # Any other nonnegative prices give a valid bound too.
        assert opt <= price_bound(values, costs, budgets, [F(rng.randint(0, 6), 2) for _ in range(m)])
        runs += 1
print(f"{runs} random lists: bound valid and loss below budgets x V each time;"
      f" chosen set optimal in {exact}; widest gap {float(widest):.2f} of the allowance")

# The constant cannot be lowered: m budgets of 1 - d, each needed in full by one project.
for m in (1, 2, 3, 5):
    d = F(1, 1000)
    eye = [[int(i == k) for i in range(m)] for k in range(m)]
    _, prices = solve([1] * m, eye, [1 - d] * m)
    assert best([1] * m, eye, [1 - d] * m) == 0
    assert price_bound([1] * m, eye, [1 - d] * m, prices) == m * (1 - d)

# One project frees room for n others (cost -n) but is too dear alone: no constant works.
for n in (2, 6, 10):
    values = [0] + [1] * n
    costs = [[1] + [0] * n, [-n] + [1] * n]
    budgets = [F(1, 2), 0]
    assert best(values, costs, budgets) == 0
    half = [F(1, 2)] * (n + 1)
    assert all(sum(c * x for c, x in zip(r, half)) <= b for r, b in zip(costs, budgets))
    assert sum(v * x for v, x in zip(values, half)) == F(n, 2)
    for p in product([F(k, 2) for k in range(0, 2 * n + 3)], repeat=2):
        assert price_bound(values, costs, budgets, p) >= F(n, 2)

d = json.loads((Path(__file__).resolve().parent.parent
                / "docs/research/price-certificate.json").read_text())
args = d["values"], d["costs"], d["budgets"]
assert certificate(*args) == ([0, 1, 3, 5], [F(1, 2), F(1)])
assert check(*args, [0, 1, 3, 5], ["1/2", 1]) == (58, F(117, 2)) and best(*args) == 58

refused = 0
for bad in (([1], [[-1]], [1]), ([1], [[1]], [-1]), ([1.5], [[1]], [1]), ([1, 2], [[1]], [1]),
            ([1], [], []), ([1], [[1]], ["x"]), ([True], [[1]], [1]), ([1], [["1/0"]], [1])):
    try:
        certificate(*bad)
    except OutOfDomain:
        refused += 1
for chosen, prices in (([0, 1, 2, 3, 4], [1, 1]), ([0], [-1, 1]), ([0, 0], [1, 1]), ([9], [1, 1]),
                       ([0], [1]), ([0], [0.5, 1])):
    try:
        check(*args, chosen, prices)
    except OutOfDomain:
        refused += 1
assert refused == 14
print("Sharp family, unlocking family, worked example and 14 refusals: ok")
