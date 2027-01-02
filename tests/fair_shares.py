# SPDX-License-Identifier: 0BSD
"""Exact rational control for EnergyLib.FairShares. Standard library only."""
from fractions import Fraction as F
from itertools import combinations
import random

rng = random.Random(20270102)


def best_total(z, M):
    """Largest sum of u with 0 <= u <= M and sum(u/z) <= n: fill the largest z first."""
    room, total = F(len(z)), F(0)
    for zj, Mj in sorted(zip(z, M), reverse=True):
        u = min(Mj, room * zj)
        total, room = total + u, room - u / zj
    return total


def solve(rows, rhs):
    n = len(rows)
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    for c in range(n):
        p = next((r for r in range(c, n) if a[r][c] != 0), None)
        if p is None:
            return None
        a[c], a[p] = a[p], a[c]
        a[c] = [x / a[c][c] for x in a[c]]
        for r in range(n):
            if r != c and a[r][c] != 0:
                a[r] = [x - a[r][c] * y for x, y in zip(a[r], a[c])]
    return [row[n] for row in a]


def best_vertex(A, M):
    """Largest sum(M*s) over s >= 0, A s <= 1, by listing the corners."""
    n, best = len(M), F(0)
    planes = [(list(r), F(1)) for r in A]
    planes += [([F(int(i == j)) for j in range(n)], F(0)) for i in range(n)]
    for pick in combinations(planes, n):
        s = solve([p[0] for p in pick], [p[1] for p in pick])
        if s and min(s) >= 0 and all(sum(x * y for x, y in zip(r, s)) <= 1 for r in A):
            best = max(best, sum(x * y for x, y in zip(M, s)))
    return best


def proportional_ok(z, S, M, bump=F(0)):
    n, m = len(z), sum(M) / max(M)
    return (n * sum(z) + S) ** 2 >= (4 * m + bump) * S ** 2


def equal_ok(t, S, M, bump=F(0)):
    n, m = len(M), sum(M) / max(M)
    return t * sum(M) * (n + 1) ** 2 >= (4 * m + bump) * S


def main():
    tight = F(10)
    for _ in range(4000):
        n = rng.randint(1, 7)
        z = [F(rng.randint(1, 12), rng.randint(1, 6)) for _ in range(n)]
        M = [zj * (1 + F(rng.randint(0, 8), 8) * (n - 1)) for zj in z]
        S = best_total(z, M)
        assert proportional_ok(z, S, M)
        tight = min(tight, sum(z) / S)
    cases = 0
    for _ in range(500):
        n, rows = rng.randint(1, 4), rng.randint(1, 3)
        A = [[F(rng.randint(0, 4), 4) for _ in range(n)] for _ in range(rows)]
        for j in range(n):
            A[rng.randrange(rows)][j] = F(1)
        M = [F(rng.randint(1, 9)) for _ in range(n)]
        t = min(1 / sum(r) for r in A if sum(r) > 0)
        assert equal_ok(t, best_vertex(A, M), M)
        cases += 1
    for k in range(1, 9):
        n = k * k
        z = [F(k, n)] * k + [F(1, n)] * (n - k)
        assert sum(z) == F(2 * k - 1, n) * k                # proportional shares keep (2k-1)/n
        assert proportional_ok(z, F(k), [F(1)] * n)
        assert not proportional_ok(z, F(k), [F(1)] * n, F(1, 1000))
        n = 2 * k - 1
        t = F(1, n + 1 - k)
        assert t * n == F(4 * n, (n + 1) ** 2) * k          # equal percentages keep 4n/(n+1)^2
        assert not equal_ok(t, F(k), [F(1)] * n, F(1, 1000))
    for n in range(1, 60):                                  # proportional never promises less
        for p in range(0, 41):
            m = 1 + F(p, 40) * (n - 1)
            x = 4 * m * n / F((n + 1) ** 2) + 1
            assert x ** 2 <= 4 * m
    for d in (10, 100, 1000):                               # on/off plants: no guarantee at all
        e = F(1, d)
        U = [(F(1), F(0)), (F(0), F(1)), (e, e)]
        z = max(U, key=lambda u: u[0] * u[1])
        assert z == (e, e) and sum(z) == 2 * e * max(sum(u) for u in U)
    print(f"ok: 4000 proportional cases, {cases} equal-percentage cases, both families exact")


if __name__ == "__main__":
    main()
