# SPDX-License-Identifier: 0BSD
"""Check the two-investment cut formula against exact primal dispatch vertices.

Nodes carry (signed demand, supply per unit of A, supply per unit of B).
Arcs carry (source, destination, base rating, rating gain from A, gain from B).
All inputs are integers or Fractions. None denotes infeasibility.
"""
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from random import Random


def cut_budget(nodes, arcs):
    rows = []
    best = Q(0)
    for inside in product((False, True), repeat=len(nodes)):
        r, a, b = (sum(row[k] for row, keep in zip(nodes, inside) if keep)
                   for k in range(3))
        for u, v, c, da, db in arcs:
            if inside[v] and not inside[u]:
                r, a, b = r - c, a + da, b + db
        if max(a, b) == 0:
            if r > 0:
                return None
            continue
        best = max(best, Q(r, max(a, b)))
        rows.append((r, a, b))
    for r, a, b in rows:
        for s, p, q in rows:
            if a > b and q > p:
                best = max(best, Q((q - p)*r + (a - b)*s, a*q - b*p))
    return best


def intersection(active):
    """Solve a square system of tight constraints. Skip singular systems."""
    m = [list(map(Q, row)) for row in active]
    for k in range(len(m)):
        pivot = next((j for j in range(k, len(m)) if m[j][k]), None)
        if pivot is None:
            return None
        m[k], m[pivot] = m[pivot], m[k]
        m[k] = [x / m[k][k] for x in m[k]]
        for j, row in enumerate(m):
            if j != k and row[k]:
                m[j] = [x - row[k]*y for x, y in zip(row, m[k])]
    return tuple(row[-1] for row in m)


def primal(nodes, arcs):
    # Coordinates are the two expenditures, then one flow per arc.
    # Rows are coefficients followed by a lower bound. The feasible set is
    # pointed by nonnegativity, so a finite minimum occurs at a vertex.
    n = len(arcs) + 2
    rows = [[int(j == k) for j in range(n)] + [0] for k in range(n)]
    for k, (_, _, c, da, db) in enumerate(arcs):
        rows.append([da, db] + [-int(j == k) for j in range(len(arcs))] + [-c])
    for i, (d, a, b) in enumerate(nodes):
        net = [int(v == i) - int(u == i) for u, v, *_ in arcs]
        rows.append([a, b] + net + [d])
    best = None
    for active in combinations(rows, n):
        z = intersection(active)
        if z is None or (best is not None and z[0] + z[1] >= best[0]):
            continue
        if all(sum(c*x for c, x in zip(row[:-1], z)) >= row[-1] for row in rows):
            best = (z[0] + z[1], z)
    return best


def check(nodes, arcs):
    opt = primal(nodes, arcs)
    budget = cut_budget(nodes, arcs)
    if budget != (None if opt is None else opt[0]):
        raise AssertionError((nodes, arcs, opt, budget))
    return opt


def certify(scenarios, x, y, prices):
    """Check one shared build, one flow per scenario and two cut prices.

    Each scenario is (nodes, arcs, flows) in the format above. A price is
    (scenario index, set of node indices, weight). Use exact arithmetic.
    Returns True on valid certificates. No cut or vertex enumeration.
    """
    def exact(*values):
        return all(type(t) in (int, Q) for t in values)

    if not exact(x, y) or min(x, y) < 0 or len(prices) != 2:
        return False
    for nodes, arcs, flows in scenarios:
        if len(arcs) != len(flows):
            return False
        spare = []
        for d, a, b in nodes:
            if not exact(d, a, b) or min(a, b) < 0:
                return False
            spare.append(a*x + b*y - d)
        for (i, j, c, a, b), flow in zip(arcs, flows):
            if not (type(i) is int and type(j) is int and 0 <= i < len(nodes)
                    and 0 <= j < len(nodes) and exact(c, a, b, flow)
                    and min(c, a, b) >= 0 and 0 <= flow <= c + a*x + b*y):
                return False
            spare[i] -= flow
            spare[j] += flow
        if any(t < 0 for t in spare):
            return False

    value = left = right = 0
    for w, inside, weight in prices:
        if not (type(w) is int and 0 <= w < len(scenarios) and exact(weight)
                and weight >= 0 and isinstance(inside, (frozenset, set))):
            return False
        nodes, arcs, _ = scenarios[w]
        if any(type(i) is not int or not 0 <= i < len(nodes) for i in inside):
            return False
        r, a, b = (sum(nodes[i][k] for i in inside) for k in range(3))
        for i, j, c, da, db in arcs:
            if j in inside and i not in inside:
                r, a, b = r - c, a + da, b + db
        value += weight*r
        left += weight*a
        right += weight*b
    return left <= 1 and right <= 1 and value == x + y


def synthetic_year():
    """A periodic stress test with a finite, empty-start, empty-end store."""
    hours = range(365*24)
    nodes = [(1, 1 if t % 24 < 12 else Q(1, 4), 0) for t in hours]
    arcs = [(t, t + 1, 0, 0, 12) for t in range(len(hours) - 1)]
    x, y = Q(8, 5), Q(3, 5)
    flows = [y*min(1 + t % 24, 23 - t % 24) for t, *_ in arcs]
    whole = (0, set(hours), Q(1, 7300))
    dim = (0, {t for t in hours if t % 24 >= 12}, Q(1, 4380))
    scenarios = [(nodes, arcs, flows)]
    assert certify(scenarios, x, y, [whole, dim])
    assert not certify(scenarios, x, y, [whole, whole])
    flows[0] += Q(1, 1000)
    assert not certify(scenarios, x, y, [whole, dim])
    print("PASS synthetic year: 8,760 hourly balances, 2 prices, cost 11/5, "
          "bad price and 1 Wh flow error rejected")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled to execute all checks.")
    synthetic_year()
    # One cut from each of two scenarios, each needing a different project.
    assert certify([([(1, 1, 0)], [], []), ([(1, 0, 1)], [], [])], 1, 1,
                   [(0, {0}, 1), (1, {0}, 1)])
    day = [(1, 1, 0), (2, Q(1, 4), 0)]
    store = [(0, 1, 0, 0, 1)]
    assert check(day, store) == (Q(19, 5), (Q(12, 5), Q(7, 5), Q(7, 5)))
    assert check(day, []) == (8, (8, 0))
    assert check([(1, 1, 0), (2, 0, 0)], [(1, 0, 0, 0, 1)]) is None
    assert check([(-2, 0, 0), (2, 0, 0)], [(0, 1, 2, 0, 0)]) == (0, (0, 0, 2))
    assert check([(3, 2, 2)], [])[0] == Q(3, 2)
    assert check([], []) == (0, (0, 0))

    rng = Random(82)
    impossible = 0
    for _ in range(100):
        n = rng.randint(1, 4)
        nodes = [(rng.randint(-3, 5), rng.randrange(3), rng.randrange(3)) for _ in range(n)]
        edges = list(permutations(range(n), 2))
        arcs = [(u, v, rng.randrange(4), rng.randrange(3), rng.randrange(3))
                for u, v in rng.sample(edges, min(len(edges), rng.randrange(4)))]
        impossible += check(nodes, arcs) is None
    print(f"PASS 6 regressions + 100 exact primal comparisons ({impossible} infeasible random grids)")
