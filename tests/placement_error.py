#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/PlacementError.lean (standard library only).

Angles are whole degrees. `pair_error` evaluates the formula of the theorem for two of several
phasor units: the largest rise of a difference of two states that stays within twice the reading
error of whole turns. `searched` finds the same number by listing every such difference. Random
cases are a test, not a proof.
"""
import heapq
import itertools
import random

TURN = 360


class OutOfDomain(ValueError):
    pass


def check(limits, error):
    n = len(limits)
    if n < 2 or any(len(row) != n for row in limits):
        raise OutOfDomain("need a square table for at least two units")
    values = [x for row in limits for x in row] + [error]
    if any(isinstance(x, bool) or not isinstance(x, int) or x < 0 for x in values):
        raise OutOfDomain("limits and the reading error are whole degrees, not negative")
    if any(limits[i][i] or limits[i][j] != limits[j][i] for i in range(n) for j in range(n)):
        raise OutOfDomain("the table has to be symmetric with zeros on the diagonal")
    if any(limits[i][j] > limits[i][k] + limits[k][j] for i, j, k in itertools.product(range(n), repeat=3)):
        raise OutOfDomain("a limit along the best route is never longer than a detour")


def pair_error(limits, error, u=0, v=1):
    """Best guaranteed error for the angle from unit `v` to unit `u`, in degrees."""
    check(limits, error)
    n, band, best = len(limits), 2 * error, 0
    for start in range(-band, band + 1):
        done, queue = {}, [(start, v)]
        while u not in done:
            height, a = heapq.heappop(queue)
            if a in done:
                continue
            done[a] = height
            for b in range(n):
                if b not in done:
                    up = height + 2 * limits[a][b]
                    heapq.heappush(queue, (min(up, (up + band) // TURN * TURN + band), b))
        best = max(best, done[u] - start)
    return best / 2


def searched(limits, error, u=0, v=1):
    """The same number from a list of all differences of two states with the same reports."""
    n, band = len(limits), 2 * error
    top = 2 * max(map(max, limits)) + band
    near = [z for z in range(-top, top + 1) if min(z % TURN, -z % TURN) <= band]
    best = 0
    others = [i for i in range(n) if i != v]
    for start in range(-band, band + 1):
        for rest in itertools.product(near, repeat=n - 1):
            z = dict(zip(others, rest))
            z[v] = start
            if z[u] - start > best and all(
                    abs(z[i] - z[j]) <= 2 * limits[i][j] for i in range(n) for j in range(i)):
                best = z[u] - start
    return best / 2


def lines(hops, per_line=30):
    return [[per_line * h for h in row] for row in hops]


def main():
    by_lines = {k: pair_error(lines([[0, k], [k, 0]]), 1) for k in range(1, 13)}
    assert by_lines == {1: 2, 2: 2, 3: 2, 4: 2, 5: 2, 6: 180, 7: 182, 8: 182, 9: 182, 10: 182, 11: 182, 12: 360}
    print("30 degrees a line, 1 degree of error:", by_lines)
    relay = lines([[0, 10, 5], [10, 0, 5], [5, 5, 0]])
    assert pair_error(relay, 1) == 2 and pair_error([row[:2] for row in relay[:2]], 1) == 182
    for limit in range(1, 361):  # within twice the error of half a turn both reports are useless
        if abs(limit - 180) <= 2:
            assert pair_error([[0, limit], [limit, 0]], 1) == limit
        elif limit < 178:
            assert pair_error([[0, limit], [limit, 0]], 1) == min(2, limit)
        else:
            assert pair_error([[0, limit], [limit, 0]], 1) < limit or limit >= 358

    rng = random.Random(20270102)
    far = 0
    for _ in range(600):
        n = rng.choice([2, 2, 3, 3, 4])
        error = rng.choice([0, 1, 1, 2]) if n < 4 else rng.choice([0, 1])
        place = [(rng.randrange(0, 260), rng.randrange(0, 130)) for _ in range(n)]
        limits = [[abs(a - c) + abs(b - d) for c, d in place] for a, b in place]
        got = pair_error(limits, error)
        assert got == searched(limits, error), (limits, error)
        far += got > 2 * error
    print("600 random placements agree with the search;", far, "of them leave whole turns open")

    bad = [([[0, 5]], 1), ([[0]], 1), ([[0, 5], [6, 0]], 1), ([[1, 5], [5, 0]], 1), ([[0, 5], [5, 0]], -1),
           ([[0, 5.0], [5.0, 0]], 1), ([[0, 9, 2], [9, 0, 2], [2, 2, 0]], 1)]
    for args in bad:
        try:
            pair_error(*args)
        except OutOfDomain:
            continue
        raise AssertionError(args)
    print(len(bad), "malformed inputs are refused")


if __name__ == "__main__":
    main()
