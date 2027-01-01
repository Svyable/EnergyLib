# SPDX-License-Identifier: 0BSD
"""Exact controls for the storage floor with charging and discharging losses.

A slot lasts one hour. Each day is a tuple of nonnegative per-unit yields.
The parameters are load, grid-side input/output ratings and the two efficiencies.
Use Python 3.11+ with no dependencies. These checks cover small rational inputs.
"""

from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import lcm


def saturation(days, load, pin, pout, ec, ed):
    """Return a sufficient plant size and the floor (None means no finite design)."""
    size = max((F(load + pin, g) for day in days for g in day if g), default=F(0))
    if load > pout and any(0 in day for day in days):
        return size, None
    net = [tuple(ec * pin if g else -F(load, ed) for g in day) for day in days]
    if any(sum(day) < 0 for day in net):
        return size, None
    # Every within-day and cross-midnight deficit appears in some pair.
    floor = F(0)
    for a, b in product(net, repeat=2):
        debt = F(0)
        for change in a + b:
            debt = max(0, debt - change)
            floor = max(floor, debt)
    return size, floor


@lru_cache(maxsize=1024)
def increments(supply, load, pin, pout, ec, ed):
    """Project the physical flow polygon onto the change in battery level.

    Allow simultaneous charging and discharging. The box of (c, d) is cut by
    d >= load + c - supply. A vertex is a box corner or an intersection with
    that line. Linearity and convexity give all changes between the extrema.
    """
    changes = [ec * c - F(d, ed)
               for c in (0, pin, supply - load, supply + pout - load)
               for d in (0, pout, load + c - supply)
               if 0 <= c <= pin and 0 <= d <= pout and load + c <= supply + d]
    return (min(changes), max(changes)) if changes else None


@lru_cache(maxsize=32768)
def advance(levels, slots, capacity):
    for low, high in slots:
        levels = frozenset(t for s in levels
                           for t in range(max(0, s + low), min(capacity, s + high) + 1))
    return levels


def viable(days, size, battery, *params):
    """Explore every reachable set of states after every word of days.

    Scale the interval endpoints and capacity to integers. Rounding every scaled
    stock down preserves these bounds on differences, so the grid is exact.
    Every initial stock is allowed. If no empty set is reachable, finite
    branching gives an infinite dispatch for each infinite word of days.
    """
    bounds = {g: increments(size * g, *params) for day in days for g in day}
    if None in bounds.values():
        return False
    unit = lcm(battery.denominator, *(x.denominator for pair in bounds.values() for x in pair))
    capacity = int(battery * unit)
    steps = {g: tuple(int(x * unit) for x in pair) for g, pair in bounds.items()}
    profiles = [tuple(steps[g] for g in day) for day in days]
    initial = frozenset(range(capacity + 1))
    seen = {initial}
    queue = [initial]
    while queue:
        states = queue.pop()
        for day in profiles:
            ends = advance(states, day, capacity)
            if not ends:
                return False
            if ends not in seen:
                seen.add(ends)
                queue.append(ends)
    return True


def check_examples():
    # Four dark slots and two weak recharges force six, not just the four
    # stored kWh consumed by the longest uninterrupted dark stretch.
    days = ((1, 1, 1, 0, 1, 0), (0, 1, 0, 1, 1, 1))
    params = (1, 2, 1, F(1, 2), F(1, 2))
    assert saturation(days, *params) == (3, 6)
    assert viable(days, 3, 6, *params)
    assert not viable(days, 30, F(11, 2), *params)
    assert not viable(days, F(5, 2), 10, *params)
    for pin, pout, expected in [(4, 1, 4), (F(3, 2), 1, None), (2, F(1, 2), None)]:
        ratings = (1, pin, pout, *params[3:])
        size, floor = saturation(days, *ratings)
        assert floor == expected
        assert viable(days, size, 4, *ratings) == (expected is not None)

    # A positive slot need not use all charger headroom to attain the floor.
    lit = ((F(1, 3), 1),)
    assert saturation(lit, 1, 2, 0, 1, 1) == (9, 0)
    assert viable(lit, 3, 0, 1, 2, 0, 1, 1)
    assert not viable(lit, 2, 0, 1, 2, 0, 1, 1)


def main():
    check_examples()
    count = 0
    for n, alphabet in [(2, range(3)), (3, range(2)), (4, range(2))]:
        for days in combinations_with_replacement(product(alphabet, repeat=n), 2):
            for params in product((0, 1), (0, 1, 2, 4), (0, 1), (1, F(1, 2)), (1, F(2, 3), F(1, 2))):
                size, floor = saturation(days, *params)
                # The largest tested battery exceeds any two-day withdrawal.
                for battery in (*range(2 * n + 1), 4 * n + 1):
                    expected = floor is not None and battery >= floor
                    if viable(days, size, battery, *params) != expected:
                        raise AssertionError((days, params, size, battery, floor))
                    count += 1
                if floor is not None:
                    assert viable(days, size, floor, *params)
                    if floor > 0:
                        assert not viable(days, size + 10, floor - F(1, 4), *params)
    print(f"{count:,} exact bus comparisons passed, plus floor and boundary controls.")


if __name__ == "__main__":
    main()
