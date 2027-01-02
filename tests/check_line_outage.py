# SPDX-License-Identifier: 0BSD
"""Check the line outage formulas with exact fractions.

Every post-outage flow is solved again from the reduced grid. The closed
formula is only compared with that answer, never used to produce it.
Run: python3 tests/check_line_outage.py
"""
from fractions import Fraction as F
import random


def solve(a, b):
    """Gauss-Jordan over the rationals. Returns None for a singular matrix."""
    n = len(a)
    m = [row[:] + [y] for row, y in zip(a, b)]
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c]), None)
        if p is None:
            return None
        m[c], m[p] = m[p], m[c]
        m[c] = [v / m[c][c] for v in m[c]]
        for r in range(n):
            if r != c and m[r][c]:
                k = m[r][c]
                m[r] = [v - k * w for v, w in zip(m[r], m[c])]
    return [row[-1] for row in m]


def flow(n, lines, inj, out=None):
    """DC flow with bus n-1 as angle reference. None if disconnected."""
    lap = [[F(0)] * n for _ in range(n)]
    for k, (i, j, x) in enumerate(lines):
        if k != out and i != j:
            for p, q, s in ((i, i, 1), (j, j, 1), (i, j, -1), (j, i, -1)):
                lap[p][q] += F(s) / x
    th = solve([r[:-1] for r in lap[:-1]], list(inj[:-1]))
    if th is None:
        return None
    th.append(F(0))
    return [F(0) if k == out else (th[i] - th[j]) / x for k, (i, j, x) in enumerate(lines)]


def energy(lines, f):
    return sum(x * v * v for (_, _, x), v in zip(lines, f))


def check(n, lines, inj):
    base = flow(n, lines, inj)
    if base is None:
        return None
    red, trips = [], 0
    for k, (i, j, x) in enumerate(lines):
        unit = [F(0)] * n
        unit[i] += 1
        unit[j] -= 1
        u = flow(n, lines, unit)
        r = 1 - u[k]
        assert 0 <= r <= 1
        red.append(r)
        after = flow(n, lines, inj, out=k)
        assert (after is None) == (r == 0), "bridge test"
        if r:
            c = base[k] / r
            formula = [base[a] + c * (u[a] - (a == k)) for a in range(len(lines))]
            assert formula == after, "outage flow"
            assert energy(lines, after) - energy(lines, base) == x * base[k] ** 2 / r
            trips += 1
    budget = len(lines) - n + 1
    assert sum(red) == budget, "redundancy budget"
    assert min(red) <= F(budget, len(lines))
    return trips


def main():
    rng = random.Random(389)
    grids = trips = 0
    while grids < 1500:
        n = rng.randint(2, 6)
        lines = [(rng.randrange(n), rng.randrange(n), F(rng.randint(1, 9), rng.randint(1, 5)))
                 for _ in range(rng.randint(n - 1, 9))]
        inj = [F(rng.randint(-9, 9)) for _ in range(n - 1)]
        inj.append(-sum(inj))
        t = check(n, lines, inj)
        if t is not None:
            grids, trips = grids + 1, trips + t
    for m in range(1, 9):  # equal parallel circuits attain the bound
        assert check(2, [(0, 1, F(1))] * m, [F(1), F(-1)]) is not None
        assert 1 - flow(2, [(0, 1, F(1))] * m, [F(1), F(-1)])[0] == F(m - 1, m)
    tri = [(0, 1, F(1)), (1, 2, F(1)), (0, 2, F(1))]
    assert flow(3, tri, [F(6), F(0), F(-6)]) == [2, 2, 4]
    assert flow(3, tri, [F(10), F(0), F(-10)], out=2) == [10, 10, 0]
    print(f"PASS {grids} connected random grids, {trips} re-solved outages, exact fractions")


if __name__ == "__main__":
    main()
