#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/FlowMeters.lean (standard library only).

Small random grids with four buses. The state is the vector of bus angles with bus 0 at zero, the
meters read line flows and bus injections within their own bounds, and every line respects a limit.
`best_error` is half the largest value of the wanted flow on differences of two states that no meter
can tell apart, found by listing the corners of the polytope. Some three meters must be as good as
all of them. On a chain of three lines with a meter on each, two meters must leave the transfer
angle open. Random cases are a test, not a proof.
"""
from fractions import Fraction as F
from itertools import combinations, product
import random


class OutOfDomain(ValueError):
    pass


def det(a, b, c):
    return (a[0] * (b[1] * c[2] - b[2] * c[1]) - a[1] * (b[0] * c[2] - b[2] * c[0])
            + a[2] * (b[0] * c[1] - b[1] * c[0]))


def dot(a, x):
    return sum(p * q for p, q in zip(a, x))


def best_error(meters, bounds, limits, target):
    """`limits` is a list of `(row, limit)` for the states. None stands for no finite error."""
    if any(isinstance(e, float) or e < 0 for e in bounds):
        raise OutOfDomain("error bounds must be exact and not negative")
    if any(isinstance(c, float) or c < 0 for _, c in limits):
        raise OutOfDomain("limits must be exact and not negative")
    # A difference of two states within a limit is within twice the limit.
    rows = [(m, 2 * e) for m, e in zip(meters, bounds)] + [(r, 2 * c) for r, c in limits]
    best = None
    for three in combinations(rows, 3):
        a, b, c = (r for r, _ in three)
        d = det(a, b, c)
        if d == 0:
            continue
        for signs in product((1, -1), repeat=2):
            h = [three[0][1], signs[0] * three[1][1], signs[1] * three[2][1]]
            x = [F(det(*[[h[i] if j == k else three[i][0][j] for j in range(3)] for i in range(3)]), d)
                 for k in range(3)]
            if all(abs(dot(r, x)) <= u for r, u in rows):
                value = abs(dot(target, x))
                best = value if best is None else max(best, value)
    return None if best is None else best / 2


def line(b, u, v):
    """The flow on a line as a row over the angles of buses 1, 2 and 3."""
    row = [0, 0, 0, 0]
    row[u] += b
    row[v] -= b
    return row[1:]


def main():
    rng = random.Random(11)
    fewer = needed = 0
    for _ in range(250):
        pairs = [(0, 1), (1, 2), (2, 3)] + rng.sample([(0, 2), (0, 3), (1, 3)], rng.randint(1, 3))
        grid = {p: rng.randint(1, 5) for p in pairs}
        lines = {p: line(b, *p) for p, b in grid.items()}
        meters = [lines[p] for p in pairs if rng.random() < 0.8]
        for u in rng.sample(range(4), rng.randint(1, 3)):
            rows = [line(b, *(p if p[0] == u else p[::-1])) for p, b in grid.items() if u in p]
            meters.append([sum(r[j] for r in rows) for j in range(3)])
        bounds = [F(rng.randint(1, 9), rng.randint(1, 4)) for _ in meters]
        limits = [(lines[p], F(rng.randint(2, 12))) for p in pairs]
        target = lines[rng.choice(pairs)]
        everything = best_error(meters, bounds, limits, target)
        assert everything is not None
        sizes = []
        for size in range(4):
            for chosen in combinations(range(len(meters)), min(size, len(meters))):
                some = best_error([meters[i] for i in chosen], [bounds[i] for i in chosen], limits, target)
                assert some >= everything
                if some == everything:
                    sizes.append(size)
                    break
        assert sizes, "three meters were not enough"
        fewer += len(meters) > min(sizes)
        needed += min(sizes) >= 2
    print(f"250 grids: some three meters are as good as all ({fewer} had meters to spare, "
          f"{needed} needed at least two)")

    chain = [line(2, 0, 1), line(3, 1, 2), line(5, 2, 3)]
    ends = line(1, 0, 3)
    e = [F(1, 2), F(1, 3), F(1, 5)]
    assert best_error(chain, e, [], ends) == e[0] / 2 + e[1] / 3 + e[2] / 5
    for j in range(3):
        rest = [i for i in range(3) if i != j]
        # Shift every bus beyond line j: the other meters read zero and the transfer angle does not.
        x = [1 if k >= j else 0 for k in range(3)]
        assert all(dot(chain[i], x) == 0 for i in rest) and dot(ends, x) != 0
        assert best_error([chain[i] for i in rest], [e[i] for i in rest], [], ends) is None
    print("a chain of three lines needs all three meters")

    for bounds, limits in (([F(-1)] * 3, []), ([0.5] * 3, []), (e, [(chain[0], F(-2))])):
        try:
            best_error(chain, bounds, limits, ends)
        except OutOfDomain:
            continue
        raise AssertionError("accepted input outside the hypotheses")
    print("3 inputs outside the hypotheses are refused")


if __name__ == "__main__":
    main()
