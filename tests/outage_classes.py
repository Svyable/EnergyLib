#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/OutageClasses.lean: python3 -I tests/outage_classes.py

Expected unserved energy is added up over every set of outages in fractions. Nothing here uses the
proof, which moves pairs of outage rates towards each other.
"""
from fractions import Fraction as F
from itertools import product
import random


def sets(rates):
    for out in product((0, 1), repeat=len(rates)):
        w = F(1)
        for o, r in zip(out, rates):
            w *= r if o else 1 - r
        yield out, w


def unserved(cap, demand, rates):
    return sum(w * max(0, demand - sum(c for c, o in zip(cap, out) if not o))
               for out, w in sets(rates))


def shortage(cap, demand, rates):
    return sum(w for out, w in sets(rates)
               if sum(c for c, o in zip(cap, out) if not o) < demand)


def averaged(cls, rates):
    return [sum(r for r, d in zip(rates, cls) if d == c) / F(cls.count(c)) for c in cls]


# The three unit example of `three_units`.
cap, cls, weight = [100] * 3, [0] * 3, [F(9, 10), F(1, 10)]
state = [[F(1, 20)] * 3, [F(1, 20), F(1, 10), F(9, 20)]]
exact = sum(w * unserved(cap, 200, r) for w, r in zip(weight, state))
classes = sum(w * unserved(cap, 200, averaged(cls, r)) for w, r in zip(weight, state))
weather = unserved(cap, 200, [sum(w * r[i] for w, r in zip(weight, state)) for i in range(3)])
assert (exact, classes, weather) == (F(1093, 800), F(1427, 800), F(4781, 4000))
assert weather < exact < classes

# The two unit example of `shortage_chance_not_safe`.
two = [F(1, 5), F(3, 5)]
assert shortage([1, 1], 2, two) == F(17, 25)
assert shortage([1, 1], 2, averaged([0, 0], two)) == F(16, 25)

# The two unit example of `unequal_capacity_not_safe`.
assert unserved([3, 1], 4, [F(1), F(0)]) == 3
assert unserved([3, 1], 4, [F(1, 2)] * 2) == 2

rng = random.Random(20270102)
below, strict, mixed_low = 0, 0, 0
for _ in range(1500):
    n = rng.randint(2, 6)
    cls = [rng.randint(0, 2) for _ in range(n)]
    size = [rng.randint(0, 6) for _ in range(3)]
    cap = [size[c] for c in cls]
    rates = [F(rng.randint(0, 12), 12) for _ in range(n)]
    demand = rng.randint(0, sum(cap) + 2)
    a, b = unserved(cap, demand, rates), unserved(cap, demand, averaged(cls, rates))
    assert a <= b, (cap, cls, demand, rates)
    strict += a < b
    below += shortage(cap, demand, rates) > shortage(cap, demand, averaged(cls, rates))
    # Dropped premise: units of different capacity in one class.
    cap = [rng.randint(1, 6) for _ in range(n)]
    demand = rng.randint(1, sum(cap))
    mixed_low += unserved(cap, demand, rates) > unserved(cap, demand, averaged([0] * n, rates))
assert strict > 300 and below > 50 and mixed_low > 50, (strict, below, mixed_low)
print("1500 random fleets: class averages never understated unserved energy, and raised it in",
      strict)
print("They understated the chance of a shortage in", below)
print("With unequal capacities in one class they understated unserved energy in", mixed_low)
