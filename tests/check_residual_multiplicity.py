# SPDX-License-Identifier: 0BSD
"""Exact cut oracle on all binary directed three-node graphs."""
from itertools import permutations, product

nodes = range(3)
edges = list(permutations(nodes, 2))
cuts = [set(i for i in nodes if mask >> i & 1) for mask in range(8)]


def check(r, cap):
    # Saturate toward higher residual. Use a nonzero tie flow where possible.
    d = list(r)
    for (i, j), c in cap.items():
        if r[i] < r[j] or (r[i] == r[j] and i < j):
            d[i] -= c
            d[j] += c
    lines = [(sum(d[i] for i in s) -
              sum(c for (i, j), c in cap.items() if i not in s and j in s),
              len(s)) for s in cuts]
    value = {b: max(a - b * k for a, k in lines) for b in range(-4, 5)}
    for b, h in product(range(-2, 3), (1, 2)):
        diff = value[b - h] - 2 * value[b] + value[b + h]
        assert diff == sum(max(0, h - abs(x - b)) for x in r)
        assert (diff == h * r.count(b)) == all(x == b or abs(x - b) >= h for x in r)


if __name__ == "__main__":
    for ratings in product(range(2), repeat=6):
        for residuals in product(range(-2, 3), repeat=3):
            check(residuals, dict(zip(edges, ratings)))
    print("PASS: 8000 balanced instances, 80000 three-probe comparisons")
