# SPDX-License-Identifier: 0BSD
"""Exact outage panels for lossless directed grids. Run with Python 3.

Positive d[i] is net need, C[u][i] a directed rating. Each event is a pair
(shock, loss) added to d and subtracted from C, respectively. Use one unit
throughout. By default enumerate cuts and sort event exposures per cut.
With --search, enumerate admissible event sets and solve ordinary flow
problems at adaptively chosen allowances. Prefer this for small k.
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


def _validate(d, C, events, k):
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

    return d, C, events


def panel(d, C, events, k):
    """Return one witness per nonempty cut size, in order. Indices start at 0."""
    d, C, events = _validate(d, C, events, k)
    n = len(d)
    buses = range(n)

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


def _dispatch(d, C, b, *, witness=False):
    """Route surplus to deficits. The sink side of a minimum cut maximizes gap."""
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
            value = sum(residual[i][sink] for i in range(n))
            if witness:
                return value, tuple(i for i in range(n) if i not in parent)
            return value
        path, i = [], sink
        while i != source:
            path.append((parent[i], i))
            i = parent[i]
        amount = min(residual[u][v] for u, v in path)
        for u, v in path:
            residual[u][v] -= amount
            residual[v][u] += amount


def search(d, C, events, k):
    """All budgets and allowances, without cut enumeration.

    Return at most one nonempty witness per size and the flow query count.
    The envelope agrees with panel(). A size that never binds may be absent
    or have a smaller intercept. Enumerating event subsets is costly for large k.
    """
    d, C, events = _validate(d, C, events, k)
    n = len(d)
    if not n:
        return [], 0
    best, calls = {}, 0
    buses = range(n)

    def retain(w):
        r = len(w.cut)
        if r not in best or w.intercept > best[r].intercept:
            best[r] = w

    def scan(F):
        need = [d[i] + sum(events[j][0][i] for j in F) for i in buses]
        cap = [[C[u][i] - sum(events[j][1][u][i] for j in F) for i in buses]
               for u in buses]
        full = Row(tuple(buses), F, sum(need))
        retain(full)
        todo = [(Row((), F, Q(0)), full)]
        queries = 0
        while todo:
            left, right = todo.pop()
            b = (right.intercept - left.intercept) / (len(right.cut) - len(left.cut))
            value, cut = _dispatch(need, cap, b, witness=True)
            queries += 1
            outside = set(buses).difference(cut)
            a = sum((need[i] - sum(cap[u][i] for u in outside) for i in cut), Q(0))
            meeting = left.intercept - len(left.cut) * b
            if value != a - len(cut) * b or value < meeting:
                raise AssertionError(("invalid cut certificate", F, cut, b, value, a))
            if value == meeting:
                continue
            if not len(left.cut) < len(cut) < len(right.cut):
                raise AssertionError(("noninterior cut", left, right, cut))
            mid = Row(cut, F, a)
            retain(mid)
            todo.extend([(left, mid), (mid, right)])
        if queries > 2 * n - 1:
            raise AssertionError(("query bound exceeded", F, queries))
        return queries

    for q in range(min(k, len(events)) + 1):
        for F in combinations(range(len(events)), q):
            calls += scan(F)
    return [best[r] for r in sorted(best)], calls


def _check(d, C, events, k):
    rows = panel(d, C, events, k)
    found, calls = search(d, C, events, k)
    buses = range(len(d))
    cases = {}
    for q in range(min(k, len(events)) + 1):
        for F in combinations(range(len(events)), q):
            need = [d[i] + sum(events[j][0][i] for j in F) for i in buses]
            cap = [[C[u][i] - sum(events[j][1][u][i] for j in F) for i in buses]
                   for u in buses]
            cases[F] = need, cap
    for w in rows + found:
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
        if shortage(found, b) != shortage(rows, b):
            raise AssertionError(("search disagreement", b, found, rows))
        values = {F: _dispatch(need, cap, b) for F, (need, cap) in cases.items()}
        selected = max([Q(0)] + [values[w.events] for w in rows])
        if max(values.values()) != selected or selected != shortage(rows, b):
            raise AssertionError((d, C, events, k, rows, b, values))
    solves = len(cases) * len(tests) + calls
    for limit in [0, 1, Q(5, 3), 3, 10]:
        reserve = uniform_reserve(rows, limit)
        if reserve != uniform_reserve(found, limit):
            raise AssertionError(("reserve disagreement", limit, found, rows))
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


def separated_shortage(d, shocks, k, b):
    """Exact worst event set for a single allowance on an isolated grid."""
    b = _number(b)
    if isinstance(k, bool) or not isinstance(k, int) or k < 0:
        raise ValueError("event budget must be a nonnegative integer")
    d = tuple(map(_number, d))
    seen = set()
    gains = []
    for s in shocks:
        if len(s) != len(d):
            raise ValueError("inconsistent vector length")
        gain = Q(0)
        for i, delta in enumerate(map(_number, s)):
            if delta:
                if i in seen:
                    raise ValueError("multiple possible events at one bus")
                seen.add(i)
                gain += max(0, d[i] + delta - b) - max(0, d[i] - b)
        gains.append(gain)
    hits = _largest(gains, k)
    base = sum((max(0, x - b) for x in d), Q(0))
    return base + sum(x for x, _ in hits), tuple(sorted(j for _, j in hits))


def _frontier():
    # Every slope is exposed. Equality of all demands instead takes one call.
    n = 82
    zero = [[0] * n for _ in range(n)]
    rows, calls = search(list(range(n)), zero, [], 0)
    if calls != 2 * n - 1 or len(rows) != n:
        raise AssertionError((calls, len(rows)))
    for i in range(n):
        b = i - Q(1, 2)
        if shortage(rows, b) != sum(max(0, j - b) for j in range(n)):
            raise AssertionError(("missing slope", i))
    if search([1] * n, zero, [], 0)[1] != 1:
        raise AssertionError("tie should terminate")
    print(f"PASS: {n} isolated buses, {calls} flow queries for all slopes, 1 for a tie")

    # A multicell shock can contribute gains and losses at different buses.
    d = [2, -2, 0, 4, 1, 8]
    shocks = [[-1, 3, 0, 0, 0, 0], [0, 0, 4, 1, 0, 0], [0, 0, 0, 0, -2, -1]]
    for k in range(5):
        for b in [Q(-1), Q(1, 2), Q(3), Q(12)]:
            def cost(F):
                return sum(max(0, x + sum(shocks[j][i] for j in F) - b)
                           for i, x in enumerate(d))
            v, chosen = separated_shortage(d, shocks, k, b)
            options = (F for q in range(k + 1) for F in combinations(range(3), q))
            if len(chosen) > k or v != cost(chosen) or v != max(map(cost, options)):
                raise AssertionError((k, b, v, chosen))
    try:
        separated_shortage([0], [[1], [1]], 2, 1)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted overlapping events")

    # All labeled simple graphs up to five vertices, including the empty graph.
    checks = 0
    for m in range(6):
        vertices = range(m)
        edges = list(combinations(vertices, 2))
        pairs = [(u, v) for u in vertices for v in vertices]
        subsets = [list(combinations(vertices, k)) for k in range(m + 1)]
        for mask in range(1 << len(edges)):
            graph = {e for i, e in enumerate(edges) if (mask >> i) & 1}
            buses = [(u, v) for u, v in pairs if u == v or (min(u, v), max(u, v)) in graph]
            # In the second encoding a bus is a vertex, and each inward
            # rating contributes one to that vertex's need.
            need = [sum(i == v for _, v in buses) for i in vertices]
            shocks = [[(j == u) + (j == v) for u, v in buses] for j in vertices]
            worst = 0
            for k, sets in enumerate(subsets):
                clique = any(all(e in graph for e in combinations(F, 2)) for F in sets)
                for F in sets:
                    cost = sum(max(0, sum(shocks[j][i] for j in F) - 1)
                               for i in range(len(buses)))
                    intercept = sum(need[i] for i in F) - sum(
                        i in F and j not in F for j, i in buses)
                    if cost != intercept:
                        raise AssertionError(("two encodings disagree", graph, F))
                    worst = max(worst, cost)
                if clique != (worst > k * k - 1):
                    raise AssertionError((m, graph, k, worst))
                checks += 1
    print(f"PASS: {checks} graph and budget pairs, separate gains and overlap rejection")


def _evaluate():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--search", action="store_true",
                        help="use event sets and max flow instead of listing cuts")
    parser.add_argument("grid", nargs="?", help="JSON input, or omit to run the regression suite")
    parser.add_argument("--reserve", action="append", default=[], type=Q, help="reserve per bus")
    parser.add_argument("--budget", action="append", default=[], type=Q, help="total shortage limit")
    args = parser.parse_args()
    if args.grid is None:
        if args.reserve or args.budget or args.search:
            parser.error("a grid file is required for queries")
        return False
    try:
        with open(args.grid, encoding="utf-8") as stream:
            data = json.load(stream, parse_float=Q)
        events = [(e["shock"], e["loss"]) for e in data["events"]]
        if args.search:
            rows, calls = search(data["d"], data["C"], events, data["k"])
            print(f"{calls} flow queries, {len(rows)} nonempty cuts retained")
        else:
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
    _frontier()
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
