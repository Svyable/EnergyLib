# SPDX-License-Identifier: 0BSD
"""Exact-fraction control for Bridges/FleetOutage.lean, written separately from the proofs."""
from fractions import Fraction as F
from itertools import product
from random import Random

BIG, SMALL = (6, 400, F(1, 10)), (10, 100, F(1, 20))


def spread(rates):
    """Distribution of the number of units out."""
    d = [F(1)]
    for p in rates:
        d = [(d[k] if k < len(d) else 0) * (1 - p) + (d[k - 1] * p if k else 0) for k in range(len(d) + 1)]
    return d


def loss(big, small, demand):
    total = len(big) * BIG[1] + len(small) * SMALL[1]
    x, y = spread(big), spread(small)
    return sum(x[i] * y[j] for i in range(len(x)) for j in range(len(y))
               if total - BIG[1] * i - SMALL[1] * j < demand)


def extreme(n, s):
    """Rates that are 0, 1 or one common value, with sum s."""
    for o in range(n + 1):
        for m in range(n - o + 1):
            if m == 0 and o == s:
                yield [F(1)] * o + [F(0)] * (n - o)
            elif m and 0 <= s - o <= m:
                yield [F(1)] * o + [(s - o) / m] * m + [F(0)] * (n - o - m)


def equal(demand):
    return loss([BIG[2]] * BIG[0], [SMALL[2]] * SMALL[0], demand)


def worst(demand):
    return max(loss(x, y, demand) for x in extreme(BIG[0], BIG[0] * BIG[2])
               for y in extreme(SMALL[0], SMALL[0] * SMALL[2]))


assert worst(2000) == equal(2000) < F(3, 2000)
assert equal(2200) < F(9, 1250)
hidden = loss([F(1, 10)] * 6, [F(0)] * 9 + [F(1, 2)], 2200)
assert F(17, 2000) < hidden == worst(2200) <= F(43, 5000)
assert equal(2000) > F(1, 1000) and equal(2200) > F(7, 1000) and hidden > F(85, 10000)

# Random rates with the same class averages never beat the finite search.
rng = Random(1)


def rates(n, s):
    w = [F(rng.choice((0, 0, 1, 2, 5, 20))) for _ in range(n)]
    t = sum(w)
    r = [x * s / t for x in w] if t else [s / n] * n
    return r if max(r) <= 1 else [s / n] * n


limit = {d: worst(d) for d in (2000, 2200)}
for _ in range(1500):
    x, y = rates(6, F(3, 5)), rates(10, F(1, 2))
    for d, top in limit.items():
        assert loss(x, y, d) <= top

# Direct sum over every set of outages for a small fleet.
for trial in range(20):
    x, y = [F(rng.randrange(11), 10) for _ in range(3)], [F(rng.randrange(11), 10) for _ in range(4)]
    direct = F(0)
    for s in product((0, 1), repeat=7):
        w = F(1)
        for p, out in zip(x + y, s):
            w *= p if out else 1 - p
        if sum(c * (1 - out) for c, out in zip([400] * 3 + [100] * 4, s)) < 900:
            direct += w
    assert direct == loss(x, y, 900)

print(f"2000 MW: {float(equal(2000)):.6f} for equal rates, and no rates do worse")
print(f"2200 MW: {float(equal(2200)):.6f} for equal rates, {float(hidden):.6f} at worst")
