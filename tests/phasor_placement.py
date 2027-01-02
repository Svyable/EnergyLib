#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/PhasorPlacement.lean (standard library only). Angles in degrees.

`reach_groups` sorts the units of a placement into groups: within a group all angle differences can
be recovered from one snapshot within twice the reading error, between groups they cannot.
`two_states` gives the reason, two states of the grid within every line limit that produce the same
reports. The checks do not use the Lean proof.
"""
from fractions import Fraction as F
import itertools
import random


class OutOfDomain(ValueError):
    pass


def distances(n, limits):
    """Least total limit between every two buses."""
    d = [[F(0) if a == b else None for b in range(n)] for a in range(n)]
    for (a, b), limit in limits.items():
        if not (0 <= a < n and 0 <= b < n) or a == b:
            raise OutOfDomain("line outside the grid")
        if not isinstance(limit, (int, F)) or isinstance(limit, bool):
            raise OutOfDomain("limits must be exact integers or fractions")
        if limit < 0:
            raise OutOfDomain("limits must be nonnegative")
        if d[a][b] is None or limit < d[a][b]:
            d[a][b] = d[b][a] = F(limit)
    for c, a, b in itertools.product(range(n), repeat=3):
        if d[a][c] is not None and d[c][b] is not None:
            if d[a][b] is None or d[a][c] + d[c][b] < d[a][b]:
                d[a][b] = d[a][c] + d[c][b]
    if any(v is None for row in d for v in row):
        raise OutOfDomain("the grid must be connected")
    return d


def reach_groups(n, limits, units, err):
    if not isinstance(err, (int, F)) or isinstance(err, bool):
        raise OutOfDomain("err must be an exact integer or fraction")
    if err < 0 or 4 * err >= 180:
        raise OutOfDomain("err must be at least 0 and below 45 degrees")
    if not units or any(not isinstance(u, int) or not 0 <= u < n for u in units):
        raise OutOfDomain("units must be buses of the grid")
    d = distances(n, limits)
    left, groups = set(units), []
    while left:
        group, queue = set(), [min(left)]
        while queue:
            a = queue.pop()
            if a not in group:
                group.add(a)
                queue += [b for b in left if d[a][b] + 2 * err < 180]
        groups.append(sorted(group))
        left -= group
    return groups


def recover(n, limits, units, err, reports):
    """Angles of the units from one snapshot, if the placement is good enough."""
    if len(reach_groups(n, limits, units, err)) > 1:
        raise OutOfDomain("units out of reach of each other")
    d = distances(n, limits)
    first = min(units)
    angle, queue = {first: F(reports[first])}, [first]
    while queue:
        a = queue.pop()
        for b in units:
            if b not in angle and d[a][b] + 2 * err < 180:
                angle[b] = angle[a] + (reports[b] - reports[a] + 180) % 360 - 180
                queue.append(b)
    return angle


def two_states(n, limits, units, err, group):
    """Two states that differ by 360 - 4 * err between `group` and the other units, and a report
    that fits both."""
    d = distances(n, limits)

    def extend(x):
        return [min(x[u] + d[u][v] for u in x) for v in range(n)]

    low = extend({u: F(0) if u in group else -(180 - 2 * F(err)) for u in units})
    high = extend({u: 2 * F(err) if u in group else F(180) for u in units})
    return low, high, {u: F(err) if u in group else 180 + F(err) for u in units}


def circle(x):
    return abs((x + 180) % 360 - 180)


def within(limits, state):
    return all(abs(state[a] - state[b]) <= limit for (a, b), limit in limits.items())


def refused(reason, f, *args):
    try:
        f(*args)
    except OutOfDomain as e:
        assert reason in str(e), (args, e)
        return
    raise AssertionError(f"not refused: {args}")


def main():
    rng = random.Random(360)
    good = bad = 0
    for _ in range(1500):
        n = rng.randint(2, 9)
        limits = {(rng.randrange(b), b): rng.randint(0, 150) for b in range(1, n)}
        for e in itertools.combinations(range(n), 2):
            if rng.random() < .15:
                limits[e] = rng.randint(0, 150)
        units = rng.sample(range(n), rng.randint(2, n))
        err = F(rng.randint(0, 80), 2)
        groups = reach_groups(n, limits, units, err)
        if len(groups) == 1:
            good += 1
            # A random state within the limits: the extension of random values at a few buses.
            d = distances(n, limits)
            centre = [F(rng.randint(-999, 999)) for _ in range(n)]
            state = [min(centre[a] + d[a][v] for a in range(n)) for v in range(n)]
            assert within(limits, state)
            noise = {u: err * F(rng.choice((-4, 4, rng.randint(-4, 4))), 4) for u in units}
            angle = recover(n, limits, units, err, {u: (state[u] + noise[u]) % 360 for u in units})
            wrong = [angle[u] - state[u] for u in units]
            assert max(wrong) - min(wrong) <= 2 * err
        else:
            bad += 1
            low, high, report = two_states(n, limits, units, err, groups[0])
            assert within(limits, low) and within(limits, high)
            assert all(circle(s[u] - report[u]) <= err for s in (low, high) for u in units)
            u, v = groups[1][0], groups[0][0]
            assert (high[u] - high[v]) - (low[u] - low[v]) == 360 - 4 * err > 4 * err
            refused("out of reach", recover, n, limits, units, err, report)
    assert good > 300 and bad > 300
    # A chain of lines with 30 degrees each and angles read within one degree.
    chain = {(i, i + 1): 30 for i in range(12)}
    assert reach_groups(13, chain, [0, 5, 10, 12], 1) == [[0, 5, 10, 12]]
    assert reach_groups(13, chain, [0, 6, 11], 1) == [[0], [6, 11]]
    # The tie 5 * 35 + 2 * 5 / 2 = 180 is out of reach.
    tie = {(i, i + 1): 35 for i in range(5)}
    assert len(reach_groups(6, tie, [0, 5], F(5, 2))) == 2
    assert len(reach_groups(6, tie, [0, 5], F(249, 100))) == 1
    refused("45", reach_groups, 2, {(0, 1): 1}, [0], 45)
    refused("exact", reach_groups, 2, {(0, 1): 1.0}, [0], 1)
    refused("exact", reach_groups, 2, {(0, 1): 1}, [0], 0.5)
    refused("nonnegative", reach_groups, 2, {(0, 1): -1}, [0], 1)
    refused("connected", reach_groups, 3, {(0, 1): 1}, [0], 1)
    refused("line", reach_groups, 2, {(0, 2): 1}, [0], 1)
    refused("units", reach_groups, 2, {(0, 1): 1}, [], 1)
    print(good, "placements recovered,", bad, "refuted by two states; tie and refusals ok")


if __name__ == "__main__":
    main()
