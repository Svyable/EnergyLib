# SPDX-License-Identifier: 0BSD
"""Exact comparisons of renewable-site certificates with direct cost minimization."""
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from renewable_sizing import describe, windows
from renewable_sites import design, envelope, solve


def frontier(rows):
    """Return the left endpoint, storage lines and all feasible crossings."""
    lower = max((F(d, g) for d, g, c, _ in rows if not c and g), default=F(0))
    lines = {(d, g) for d, g, c, _ in rows if c} | {(0, 0)}
    corners = {F(d - e, g - h) for (d, g), (e, h) in combinations(lines, 2) if g != h}
    return lower, lines, {x for x in corners if lower <= x} | {lower}


def least_cost(curve, p, a, q):
    """Minimize on the envelope without using the tight-window criterion.

    A minimum occurs at a corner or at a stationary point of one quadratic.
    Extra candidates from inactive lines are harmless since every candidate
    pays the full maximum storage requirement.
    """
    lower, lines, corners = curve
    candidates = set(corners)
    if a:
        candidates.update(F(q * g - p, 2 * a) for _, g in lines)
    return min(p * x + a * x**2 + q * max(d - x * g for d, g in lines)
               for x in candidates if x >= lower)


def check_menu(menu):
    info = describe(menu, 0)
    if info["status"] == "no finite design":
        return 0
    x, b = F(info["plant_at_floor"]), F(info["storage_floor"])
    rows = list(windows(menu))
    curve = frontier(rows)
    segments = envelope(rows)
    count = 0
    # Panel price, battery price, common quadratic, local quadratic, site fee.
    for p, q, shared, local, fee in [(2, 1, 0, 0, 1), (1, 5, 0, 8, 3),
                                      (1, 2, 1, 2, 1), (1, 1, 0, 1, 0),
                                      (1, 3, 0, 3, 1)]:
        def fixed(m):
            return p * x + (shared + F(local, m)) * x**2 + q * b + fee * m

        # Compare against the entire finite range, including an upper neighbor
        # for each tested n. Reoptimize both generation and storage at every m.
        counts = range(1, 7)
        best = min(fixed(m) for m in counts)
        opt = {m: least_cost(curve, p, shared + F(local, m), q) + fee * m for m in counts}
        joint = min(opt.values())
        result = solve(menu, p, shared, local, q, fee)
        if fee or not local or not curve[0]:
            # In this small grid, verify the optimum lies before the upper bound.
            assert opt[5] <= opt[6]
            assert F(result["minimum_cost"]) == joint
            assert result["sites"] == min(m for m in counts if opt[m] == joint)
        else:
            assert result["status"] == "unattained infimum"
            assert F(result["infimum"]) == least_cost(curve, p, shared, q) < joint
        for n in range(1, 6):
            a = shared + F(local, n)
            value, plant, store = design(segments, p, a, q)
            assert value + fee * n == opt[n]
            assert plant >= curve[0] and store == max(d - g * plant for d, g in curve[1])
            tight = x == 0 or any(g > 0 and d == x * g + c * b and
                                  c * (p + 2 * a * x) <= q * g for d, g, c, _ in rows)
            assert tight == (fixed(n) == opt[n])
            bracket = fee * n * (n - 1) <= local * x**2 <= fee * n * (n + 1)
            assert bracket == (fixed(n) == best)
            nearby = min(opt[m] for m in counts if abs(m - n) <= 1)
            for cost in [fixed(n), opt[n]]:
                assert (cost == nearby) == (cost == joint)
            count += 1
    return count


def check():
    # Enumerate unequal allocations directly on a small integer grid.
    for n in range(1, 5):
        for sizes in product(range(4), repeat=n):
            mean = F(sum(sizes), n)
            excess = sum(t**2 for t in sizes) - n * mean**2
            assert excess == sum((t - mean)**2 for t in sizes)
            assert (excess == 0) == (len(set(sizes)) == 1)

    twilight = (((1, 3), (1, 1), (1, 0)), ((1, 0), (1, 1), (1, 3)))
    curve = frontier(list(windows(twilight)))
    # Strictly optimal on each coordinate, yet a joint change saves 1/4.
    # p=1, q=5, common=0, local=8, fee=3. At x=1 and B=2 choose two sites.
    assert 3 * 2 * 1 < 8 < 3 * 2 * 3 and 1 + 2 * 4 < 5 * 2
    assert least_cost(curve, 1, 4, 5) + 6 == 21
    assert least_cost(curve, 1, 8, 5) + 3 == F(83, 4)
    # An interior optimum at x=5/6, B=7/3 catches endpoint-only minimization.
    assert least_cost(curve, 1, 3, 3) == F(119, 12)

    # Fixed one-unit plant, with a very large optimum and an exact count tie.
    day = (((1, 1),),)
    assert solve(day, 1, 0, 10**18, 1, 1)["sites"] == 10**9
    assert solve(day, 1, 0, 6, 1, 1)["sites"] == 2
    assert solve((((1, 0),),), 1, 0, 1, 1, 1)["status"] == "no finite design"
    assert solve(day, 1, 0, 0, 1, 0)["sites"] == 1
    days = product(product(range(2), repeat=2), repeat=2)
    count = sum(check_menu(menu) for menu in combinations_with_replacement(days, 2))
    count += check_menu(twilight)
    print(f"Passed {count} exact price, site-count and joint tests plus allocation checks.")


if __name__ == "__main__":
    check()
