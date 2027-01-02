# SPDX-License-Identifier: 0BSD
"""Exact regression for wind and solar with unknown dependence.

Masses are whole numbers of equal units, so the extreme joint laws are
pairings of units (Birkhoff). Every pairing is tried. The cut, split and
coupling formulas are only compared with that search.
Run: python3 tests/check_dependence.py
"""
from fractions import Fraction as F
from itertools import accumulate, permutations
import random


def units(mass):
    return [i for i, m in enumerate(mass) for _ in range(m)]


def worst(a, b, w, s, event):
    cuts = [sum(a[k] for k in range(len(a)) if w[k] < w[i])
            + sum(b[j] for j in range(len(b)) if event(w[i], s[j])) for i in range(len(a))]
    return min([sum(a)] + cuts)


def two_block(a, b, w, s, M, N):
    """The explicit joint law of the Lean proof, in exact fractions."""
    oi = sorted(range(len(a)), key=lambda i: w[i])
    oj = sorted(range(len(b)), key=lambda j: s[j])
    m = F(M, N)

    def C(x, y):
        return (max(F(0), min(x, m) + min(y, m) - m)
                + max(F(0), max(x, m) + max(y, m) - 1 - m))

    xs = [F(0)] + [F(v, N) for v in accumulate(a[i] for i in oi)]
    ys = [F(0)] + [F(v, N) for v in accumulate(b[j] for j in oj)]
    P = [[F(0)] * len(b) for _ in a]
    for p, i in enumerate(oi):
        for q, j in enumerate(oj):
            P[i][j] = (C(xs[p + 1], ys[q + 1]) - C(xs[p], ys[q + 1])
                       - C(xs[p + 1], ys[q]) + C(xs[p], ys[q]))
    return P


def check(a, b, w, s, D):
    N = sum(a)
    ui, uj = units(a), units(b)
    short = lambda x, y: x + y < D
    loss, eue = [], []
    for p in set(permutations(uj)):
        loss.append(sum(short(w[i], s[j]) for i, j in zip(ui, p)))
        eue.append(sum(max(0, D - w[i] - s[j]) for i, j in zip(ui, p)))
    M = worst(a, b, w, s, short)
    assert M == max(loss), "worst loss"
    low = N - worst(a, b, [-x for x in w], [-y for y in s], lambda x, y: not short(-x, -y))
    assert low == min(loss), "best loss"
    P = two_block(a, b, w, s, M, N)
    assert all(v >= 0 for row in P for v in row)
    assert [sum(r) for r in P] == [F(x, N) for x in a]
    assert [sum(c) for c in zip(*P)] == [F(x, N) for x in b]
    assert sum(P[i][j] for i in range(len(a)) for j in range(len(b)) if short(w[i], s[j])) == F(M, N)
    ind = sum(a[i] * b[j] for i in range(len(a)) for j in range(len(b)) if short(w[i], s[j]))
    assert M * (M + 1) <= 2 * ind or M == 0, "square-root law on equal units"
    split = min(sum(x * max(0, t - v) for x, v in zip(a, w))
                + sum(x * max(0, D - t - v) for x, v in zip(b, s))
                for t in set(w) | {D - v for v in s})
    assert split == max(eue), "worst expected shortage"
    return loss


def main():
    rng = random.Random(1981)
    # zero output, a zero mass, ties, exact demand match, unequal masses
    check([3, 0, 2], [1, 4], [0, 0, 5], [0, 3], 5)
    check([2, 2, 1], [5], [0, 1, 1], [0], 1)
    assert set(check([1, 1], [1, 1], [0, 1], [0, 1], 1)) == {0, 1}  # 0 + 1 meets demand 1
    for _ in range(1500):
        N = rng.randint(1, 6)
        a, b = [0] * rng.randint(1, 4), [0] * rng.randint(1, 4)
        for m in (a, b):
            for _ in range(N):
                m[rng.randrange(len(m))] += 1
        check(a, b, [rng.randint(0, 5) for _ in a], [rng.randint(0, 5) for _ in b],
              rng.randint(-1, 11))
    for n in (2, 5, 100):
        for m in range(n + 1):
            e = [1] * n
            assert worst(e, e, range(n), range(n), lambda x, y: x + y < m) == m
            assert 2 * sum(i + j < m for i in range(n) for j in range(n)) == m * (m + 1)
    # not downward: equal levels, independent mass 1/n but one pairing gives 1
    for n in (2, 10, 50):
        assert F(sum(i == j for i in range(n) for j in range(n)), n * n) == F(1, n)
    print("PASS 1503 systems against every pairing, sharp grids to n = 100, diagonal falsifier")


if __name__ == "__main__":
    main()
