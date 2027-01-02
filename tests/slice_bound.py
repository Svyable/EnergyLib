# SPDX-License-Identifier: 0BSD
"""Exact checks of the slice bound on small random networks, with fractions.

For random sites on a line, random edges, random objects and capacities chosen to make every
threshold cut feasible, the weighted edge lengths must be at least the weighted widths. The
triangle with capacity 1/2 on every edge must give equality for every projection.
"""
from fractions import Fraction as Q
import itertools, random

rng = random.Random(20270102)

def check(n_sites, n_edges, n_objects):
    t = [Q(rng.randint(-6, 6)) for _ in range(n_sites)]
    edges = [tuple(rng.sample(range(n_sites), 2)) for _ in range(n_edges)]
    objs = [(Q(rng.randint(0, 4)), set(rng.sample(range(n_sites), rng.randint(1, n_sites))))
            for _ in range(n_objects)]
    values = sorted(set(t))
    # smallest uniform capacity that makes every threshold cut feasible (or skip)
    def crossing(tau, e):
        a, b = e
        return (t[a] <= tau) != (t[b] <= tau)
    def demand(tau):
        return sum(bi for bi, S in objs if any(t[v] <= tau for v in S) and any(t[v] > tau for v in S))
    caps = [Q(rng.randint(0, 5)) for _ in edges]
    ok = all(demand(tau) <= sum(c for c, e in zip(caps, edges) if crossing(tau, e)) for tau in values)
    lhs = sum(bi * (max(t[v] for v in S) - min(t[v] for v in S)) for bi, S in objs)
    rhs = sum(c * abs(t[a] - t[b]) for c, (a, b) in zip(caps, edges))
    if ok:
        assert lhs <= rhs, (t, edges, objs, caps)
    return ok

feasible = sum(check(rng.randint(2, 6), rng.randint(1, 8), rng.randint(0, 4)) for _ in range(20000))
assert feasible > 1000, feasible

# triangle: equality for every projection, and feasibility of all 8 cuts
for t in itertools.product(range(-3, 4), repeat=3):
    lhs = max(t) - min(t)
    rhs = sum(Q(1, 2) * abs(t[e] - t[(e + 1) % 3]) for e in range(3))
    assert lhs == rhs
for A in itertools.product([False, True], repeat=3):
    dem = 1 if any(A) and not all(A) else 0
    cap = sum(Q(1, 2) for e in range(3) if A[e] != A[(e + 1) % 3])
    assert dem <= cap
print("slice bound: checked", feasible, "feasible random networks and the triangle")
