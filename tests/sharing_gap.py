# SPDX-License-Identifier: 0BSD
"""Exact checks for EnergyLib/Planning/SharingGap.lean, in rational arithmetic."""
from fractions import Fraction as F
from itertools import product

def cuts(n):
    for mask in range(1, 2 ** n - 1):
        yield {v for v in range(n) if mask >> v & 1}

def capacity(n, c, A):
    return sum(w for (u, v), w in c.items() if (u in A) != (v in A))

for n in range(2, 9):
    cyc = {(i, (i + 1) % n): F(1, 2) for i in range(n)}
    if n == 2:
        cyc = {(0, 1): F(1, 2), (1, 0): F(1, 2)}
    assert sum(cyc.values()) == F(n, 2)
    assert all(capacity(n, cyc, A) >= 1 for A in cuts(n))
    path = {(i, i + 1): 1 for i in range(n - 1)}
    assert sum(path.values()) == n - 1
    assert all(capacity(n, path, A) >= 1 for A in cuts(n))

# Whole units: no feasible 0/1 choice of at most n - 2 unordered edges, for n up to 5.
for n in range(2, 6):
    edges = [(u, v) for u in range(n) for v in range(u + 1, n)]
    best = min(sum(x) for x in product((0, 1), repeat=len(edges))
               if all(capacity(n, {e: w for e, w in zip(edges, x)}, A) >= 1 for A in cuts(n)))
    assert best == n - 1, (n, best)

# Three sites at 0, 1, 2: the best single-direction certificate is lam = 1/2, worth 1 < 3/2.
pos = [0, 1, 2]
lam = min(F(1, abs(pos[u] - pos[v])) for u in range(3) for v in range(3) if u != v)
assert lam * (max(pos) - min(pos)) == 1
tri = {(0, 1): F(1, 2), (1, 2): F(1, 2), (2, 0): F(1, 2)}
assert all(capacity(3, tri, A) >= 1 for A in cuts(3)) and sum(tri.values()) == F(3, 2)
print("sharing gap: cycle, path, whole-unit minimum for n <= 5, collinear falsifier all pass")
