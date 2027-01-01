# SPDX-License-Identifier: 0BSD
"""Exact outage panels for small lossless directed grids. Run with Python 3.

Positive d[i] is net need, C[u][i] a directed rating. Each event is a pair
(shock, loss) added to d and subtracted from C, respectively. Use one unit
throughout. Selection enumerates cuts, not all event sets. The regression
oracle separately enumerates event sets and solves directed flow problems.
"""

import argparse
import json
from collections import deque
from fractions import Fraction as Q
from itertools import combinations
from random import Random
from typing import NamedTuple


class Row(NamedTuple):
    cut: tuple
    events: tuple
    intercept: Q


def _number(x):
    if isinstance(x, bool) or not isinstance(x, (int, Q)):
        raise TypeError("use integers or fractions.Fraction")
    return Q(x)


def _largest(values, k):
    positive = [(x, j) for j, x in enumerate(values) if x > 0]
    return sorted(positive, reverse=True)[:k]


def panel(d, C, events, k):
    """Return one witness per nonempty cut size, in order. Indices start at 0."""
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError("event budget must be a nonnegative integer")
    n = len(d)
    buses = range(n)

    def vector(xs):
        if len(xs) != n:
            raise ValueError("inconsistent vector length")
        return tuple(map(_number, xs))

    def matrix(rows):
        if len(rows) != n:
            raise ValueError("inconsistent matrix height")
        return tuple(map(vector, rows))

    d, C = vector(d), matrix(C)
    events = [(vector(s), matrix(lost)) for s, lost in events]
    for u in buses:
        for i in buses:
            worst = _largest((lost[u][i] for _, lost in events), k)
            if sum(x for x, _ in worst) > C[u][i]:
                raise ValueError("some admissible events leave a negative rating")

    def row(cut):
        imports = [(u, i) for u in buses if u not in cut for i in cut]
        base = sum(d[i] for i in cut) - sum(C[u][i] for u, i in imports)
        exposure = (sum(s[i] for i in cut) + sum(lost[u][i] for u, i in imports)
                    for s, lost in events)
        hits = _largest(exposure, k)
        return Row(cut, tuple(sorted(j for _, j in hits)), base + sum(x for x, _ in hits))

    return [max(map(row, combinations(buses, r)), key=lambda w: w.intercept)
            for r in range(1, n + 1)]


def shortage(rows, b):
    """Worst minimum total excess after common allowance b per bus."""
    b = _number(b)
    return max([Q(0)] + [w.intercept - len(w.cut) * b for w in rows])


def uniform_reserve(rows, limit):
    """Least common nonnegative allowance that keeps excess within limit."""
    limit = _number(limit)
    if limit < 0:
        raise ValueError("negative aggregate shortage budget")
    return max([Q(0)] + [(w.intercept - limit) / len(w.cut) for w in rows])


def _dispatch(d, C, b):
    """Independent oracle. Route surplus to deficits with augmenting paths."""
    n = len(d)
    source, sink = n, n + 1
    residual = [list(row) + [0, 0] for row in C] + [[0] * (n + 2) for _ in range(2)]
    for i, need in enumerate(d):
        residual[source][i] = max(0, b - need)
        residual[i][sink] = max(0, need - b)
    while True:
        parent = {source: source}
        queue = deque([source])
        while queue and sink not in parent:
            u = queue.popleft()
            for i, value in enumerate(residual[u]):
                if value > 0 and i not in parent:
                    parent[i] = u
                    queue.append(i)
        if sink not in parent:
            return sum(residual[i][sink] for i in range(n))
        path, i = [], sink
        while i != source:
            path.append((parent[i], i))
            i = parent[i]
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount


def _check(d, C, events, k):
    rows = panel(d, C, events, k)
    buses = range(len(d))
    cases = {}
    for q in range(min(k, len(events)) + 1):
        for F in combinations(range(len(events)), q):
            need = [d[i] + sum(events[j][0][i] for j in F) for i in buses]
            cap = [[C[u][i] - sum(events[j][1][u][i] for j in F) for i in buses]
                   for u in buses]
            cases[F] = need, cap
    for w in rows:
        need, cap = cases[w.events]
        gap = sum(need[i] - sum(cap[u][i] for u in buses if u not in w.cut)
                  for i in w.cut)
        if gap != w.intercept:
            raise AssertionError((w, gap))
    # Include every pairwise line intersection, including the empty cut.
    a = [Q(0)] + [w.intercept for w in rows]
    points = sorted({(a[j] - a[i]) / (j - i) for i, j in combinations(range(len(a)), 2)}
                    | {Q(0)})
    tests = points + [(x + y) / 2 for x, y in zip(points, points[1:])]
    tests += [points[0] - 1, points[-1] + 1]
    for b in tests:
        values = {F: _dispatch(need, cap, b) for F, (need, cap) in cases.items()}
        selected = max([Q(0)] + [values[w.events] for w in rows])
        if max(values.values()) != selected or selected != shortage(rows, b):
            raise AssertionError((d, C, events, k, rows, b, values))
    solves = len(cases) * len(tests)
    for limit in [0, 1, Q(5, 3), 3, 10]:
        reserve = uniform_reserve(rows, limit)
        if max(_dispatch(d, C, reserve) for d, C in cases.values()) > limit:
            raise AssertionError(("infeasible reserve", limit, reserve))
        solves += len(cases)
        if reserve > 0:
            if max(_dispatch(d, C, reserve / 2) for d, C in cases.values()) <= limit:
                raise AssertionError(("smaller reserve passes", limit, reserve))
            solves += len(cases)
    return solves


def _sharp(n):
    zeros = [[0] * n for _ in range(n)]
    hits = [([2 * n - r] * r + [0] * (n - r), zeros) for r in range(1, n + 1)]
    rows = panel([0] * n, zeros, hits, 1)
    for r in range(1, n + 1):
        b = 2 * n - 2 * r
        values = [_dispatch(s, zeros, b) for s, _ in hits]
        if (values[r - 1] != r * r or shortage(rows, b) != r * r
                or max([0] + values[:r - 1] + values[r:]) >= r * r):
            raise AssertionError((n, r, values))


def _evaluate():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("grid", nargs="?", help="JSON input, or omit to run the regression suite")
    parser.add_argument("--reserve", action="append", default=[], type=Q, help="reserve per bus")
    parser.add_argument("--budget", action="append", default=[], type=Q, help="total shortage limit")
    args = parser.parse_args()
    if args.grid is None:
        if args.reserve or args.budget:
            parser.error("a grid file is required for queries")
        return False
    try:
        with open(args.grid, encoding="utf-8") as stream:
            data = json.load(stream, parse_float=Q)
        events = [(e["shock"], e["loss"]) for e in data["events"]]
        rows = panel(data["d"], data["C"], events, data["k"])
        for w in rows:
            print(f"cut {w.cut}, events {w.events}: {w.intercept} - {len(w.cut)} b")
        for b in args.reserve:
            v = shortage(rows, b)
            print(f"reserve per bus {b}: worst shortage {v}")
            for w in rows:
                if v > 0 and w.intercept - len(w.cut) * b == v:
                    print(f"  binding cut {w.cut}, events {w.events}")
        for limit in args.budget:
            print(f"budget {limit}: least reserve per bus {uniform_reserve(rows, limit)}")
    except (KeyError, OSError, TypeError, ValueError) as error:
        parser.error(str(error))
    return True


def main():
    if _evaluate():
        return
    # Three possible events, at most one realized. Synthetic kW.
    zero = [[0] * 3 for _ in range(3)]
    demand = [-6, 3, 3]
    capacity = [[0, 5, 4], [0, 0, 2], [0, 0, 0]]
    events = [([8, 0, 0], zero),
              ([0, 0, 2], [[0, 4, 4], zero[1], zero[2]]),
              ([0, 4, 0], [[0, 2, 0], zero[1], zero[2]])]
    rows = panel(demand, capacity, events, 1)
    for w in rows:
        print(f"cut {w.cut}, events {w.events}: {w.intercept} - {len(w.cut)} b")
    if [w.intercept for w in rows] != [4, 7, 8]:
        raise AssertionError(rows)
    if uniform_reserve(rows, 3) != 2 or uniform_reserve(rows, 0) != 4:
        raise AssertionError(rows)
    print("Least uniform reserves at budgets 3 and 0 kW: 2 and 4 kW per bus")
    solves = _check(demand, capacity, events, 1) + _check([], [], [], 0)
    try:
        panel(demand, capacity, events, 2)
    except ValueError:
        pass  # Combined damage of 6 exceeds the 5 kW rating.
    else:
        raise AssertionError("accepted overlapping damage above rating")

    rng = Random(389)
    for trial in range(60):
        n, m = 1 + trial % 5, trial // 10
        buses = range(n)
        d = [Q(rng.randint(-12, 12), 3) for _ in buses]
        events = [([Q(rng.randint(-5, 7), 2) for _ in buses],
                   [[Q(rng.randint(-1, 3), 2) for _ in buses] for _ in buses])
                  for _ in range(m)]
        C = [[rng.randrange(3) + sum(max(0, lost[u][i]) for _, lost in events)
              for i in buses] for u in buses]
        solves += _check(d, C, events, rng.randrange(m + 2))
    for n in range(1, 11):
        _sharp(n)
    print(f"PASS: {solves} exact dispatch solves on 62 grids; sharpness for n = 1..10")


if __name__ == "__main__":
    main()
