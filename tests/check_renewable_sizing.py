# SPDX-License-Identifier: 0BSD
"""Exact small-instance checks for sizing renewable supply under arbitrary day orders.

Each day is a tuple of (demand, yield per unit) pairs. Storage is usable energy
above reserve. Run with Python 3.11+ and no dependencies. Use --all-scales
to sweep the full rational grid instead of testing the boundary. These finite
checks complement the Lean proof, which covers real inputs.
"""

from bisect import bisect_left
from fractions import Fraction
from functools import lru_cache
from itertools import combinations_with_replacement, product
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'scripts'))
from renewable_sizing import describe, minimum, windows


def minimum_scale(menu, storage):
    return minimum(windows(menu), storage)[0]


@lru_cache(maxsize=65536)
def advance(levels, day, capacity, p, q):
    """Enumerate every attainable end level, without assuming a greedy policy."""
    for demand, generation in day:
        next_levels = set()
        for start in levels:
            low = start - q * demand
            high = low + p * generation
            next_levels.update(range(max(0, low), min(capacity, high) + 1))
        levels = frozenset(next_levels)
    return levels


def viable(menu, storage, scale):
    """Explore sets of possible states after each word of days.

    Multiplication by the denominator gives integer bounds. Rounding all scaled
    states down preserves integer lower and upper bounds on their differences.
    An empty set exhibits a failing word. Otherwise every infinite word has an
    infinite plan by finite branching. No initial state or midnight reset is fixed.
    """
    p, q = scale.numerator, scale.denominator
    capacity = storage * q
    initial = frozenset(range(capacity + 1))
    seen = {initial}
    todo = [initial]
    while todo:
        levels = todo.pop()
        for day in menu:
            ends = advance(levels, day, capacity, p, q)
            if not ends:
                return False
            if ends not in seen:
                seen.add(ends)
                todo.append(ends)
    return True


def check(all_scales):
    # Each day alone needs 4/3. Two adjacent dim slots force 1 + 2x >= 4.
    a, b = ((2, 2), (2, 1)), ((2, 1), (2, 2))
    assert minimum_scale((a,), 1) == minimum_scale((b,), 1) == Fraction(4, 3)
    assert minimum_scale((a, b), 1) == Fraction(3, 2)
    assert viable((a, b), 1, Fraction(3, 2))
    assert not viable((a, b), 1, Fraction(4, 3))

    # Two adjacent dark slots require two stored units, whatever the scale.
    dark = (((1, 2), (1, 0)), ((1, 0), (1, 2)))
    assert minimum_scale(dark, 1) is None
    assert not viable(dark, 1, 100)
    assert minimum_scale(dark, 2) == 1
    assert viable(dark, 2, 1)

    # Exact budget example, storage floor and a day that cannot be repeated.
    twilight = (((1, 3), (1, 1), (1, 0)), ((1, 0), (1, 1), (1, 3)))
    result = describe(twilight, Fraction(5, 2))
    assert (result["minimum_plant"], result["storage_floor"], result["plant_at_floor"]) == (
        "3/4", "2", "1")
    assert describe(twilight, 1)["status"] == "storage below floor"
    assert describe((((1, 0),),), 100)["status"] == "no finite design"
    assert describe((((0, 0),),), 0)["minimum_plant"] == "0"
    assert describe((((Fraction(1, 4), Fraction(1, 3)),),), 0)["minimum_plant"] == "3/4"

    count = 0
    for n, top in [(2, 2), (3, 1)]:
        days = list(product(product(range(top + 1), repeat=2), repeat=n))
        # All possible nonnegative cut ratios for these menus, including zero.
        limit = 2 * n * top
        scales = sorted({Fraction(i, j) for i in range(limit + 1) for j in range(1, limit + 1)})
        for menu in combinations_with_replacement(days, 2):
            result = describe(menu, 0)
            if result["status"] != "no finite design":
                floor = int(result["storage_floor"])
                scale = Fraction(result["plant_at_floor"])
                assert viable(menu, floor, scale)
                if floor:
                    assert not viable(menu, floor - 1, scales[-1])
            else:
                assert not viable(menu, limit, scales[-1])
            for storage in range(4):
                threshold = minimum_scale(menu, storage)
                # Viability is monotone. Test the two sides of the boundary by
                # default, or sweep the entire grid with --all-scales.
                k = len(scales) if threshold is None else bisect_left(scales, threshold)
                if threshold is not None and scales[k] != threshold:
                    raise AssertionError(("outside grid", threshold))
                grid = scales if all_scales else scales[max(0, k - 1):k + 1]
                for scale in grid:
                    expected = threshold is not None and scale >= threshold
                    if viable(menu, storage, scale) != expected:
                        raise AssertionError((menu, storage, threshold, scale))
                    count += 1
    print(f"{count:,} exact comparisons passed.")


if __name__ == "__main__":
    check("--all-scales" in sys.argv)
