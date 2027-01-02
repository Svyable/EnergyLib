# SPDX-License-Identifier: 0BSD
"""Exact checks for EnergyLib/Planning/TreeExact.lean, in rational arithmetic."""
import random
from fractions import Fraction as F

rng = random.Random(20270102)

def cuts(n):
    for mask in range(1, 2 ** n - 1):
        yield {v for v in range(n) if mask >> v & 1}

def splits(S, A):
    return any(v in A for v in S) and any(v not in A for v in S)

trees = 0
for _ in range(400):
    n = rng.randint(2, 7)
    parent = {v: rng.randrange(v) for v in range(1, n)}
    def chain(w):
        out = [w]
        while w != 0:
            w = parent[w]
            out.append(w)
        return out
    below = {e: {w for w in range(n) if e in chain(w)} for e in parent}
    objs = [(set(rng.sample(range(n), rng.randint(1, n))), F(rng.randint(0, 5), rng.randint(1, 3)))
            for _ in range(rng.randint(1, 4))]
    demand = lambda A: sum(b for S, b in objs if splits(S, A))
    c = {e: demand(below[e]) for e in parent}
    for A in cuts(n):
        cap = sum(c[e] for e in parent if (e in A) != (parent[e] in A))
        assert demand(A) <= cap, (parent, objs, A)
    for e in parent:
        crossing = [f for f in parent if (f in below[e]) != (parent[f] in below[e])]
        assert crossing == [e]
    # cost formula: each object pays the edges that separate its sites
    w = {e: F(rng.randint(0, 4)) for e in parent}
    lhs = sum(w[e] * c[e] for e in parent)
    rhs = sum(b * sum(w[e] for e in parent if splits(S, below[e])) for S, b in objs)
    assert lhs == rhs
    trees += 1

# Half a unit around a cycle: feasible, total n/2, below the n - 1 that any whole-unit choice needs.
for n in range(3, 9):
    cyc = {(i, (i + 1) % n): F(1, 2) for i in range(n)}
    assert all(sum(x for (u, v), x in cyc.items() if (u in A) != (v in A)) >= 1 for A in cuts(n))
    assert sum(cyc.values()) == F(n, 2) < n - 1

# Two sites: x on (0, 1) and y on (1, 0) with x + y >= 1 is the mix x/(x+y), y/(x+y) of single units.
for _ in range(200):
    x, y = F(rng.randint(0, 9), 4), F(rng.randint(0, 9), 4)
    if x + y < 1:
        continue
    t = x + y
    assert x / t + y / t == 1 and x / t <= x and y / t <= y
print("tree exact:", trees, "random trees with cut, cost and edge checks; cycle and two-site cases pass")
