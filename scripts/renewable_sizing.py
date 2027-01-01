# SPDX-License-Identifier: 0BSD
"""Exact inverse sizing for the lossless renewable-storage model.

Read JSON on stdin, with 'storage' and a nonempty 'days' list. Each day is a
nonempty list of [demand, yield per unit] slots. Use kWh per slot, integers,
decimals or quoted fractions. All quantities must be nonnegative.
"""
from fractions import Fraction
from itertools import product
import json
import sys


def windows(days):
    """Yield (demand, generation, storage credit, window ID), zero-based [i,j)."""
    n = len(days[0])
    prefix = []
    for a, day in enumerate(days):
        p = [(0, 0)]
        for d, g in day:
            p.append((p[-1][0] + d, p[-1][1] + g))
        prefix.append(p)
        yield *p[-1], 0, ("balance", a)
        for i in range(n):
            for j in range(i + 1, n + 1):
                yield p[j][0] - p[i][0], p[j][1] - p[i][1], 1, ("within", a, i, j)
    # Empty pieces reduce to the within-day test or nonnegativity.
    for a, b in product(range(len(days)), repeat=2):
        p, q = prefix[a], prefix[b]
        for i in range(n):
            d, g = p[n][0] - p[i][0], p[n][1] - p[i][1]
            for j in range(1, n + 1):
                yield d + q[j][0], g + q[j][1], 1, ("midnight", a, i, b, j)


def minimum(rows, storage):
    """Return the least scale and a forcing window, or None and a counterexample."""
    size, witness = Fraction(0), None
    for d, g, credit, tag in rows:
        need = d - credit * storage
        if g == 0:
            if need > 0:
                return None, tag
        elif need * size.denominator > size.numerator * g:
            size, witness = Fraction(need, g), tag
    return size, witness


def describe(days, storage):
    if not days or not days[0] or any(len(day) != len(days[0]) for day in days):
        raise ValueError("Use nonempty days of equal length.")
    if storage < 0 or any(d < 0 or g < 0 for day in days for d, g in day):
        raise ValueError("Energy, yield and storage must be nonnegative.")
    floor, dark = 0, None
    for d, g, credit, tag in windows(days):
        if g != 0:
            continue
        if not credit and d > 0:
            return {"status": "no finite design", "witness": tag}
        if d > floor:
            floor, dark = d, tag
    first, limiting = minimum(windows(days), floor)
    size, witness = minimum(windows(days), storage)
    return {"status": "feasible" if size is not None else "storage below floor",
            "usable_storage": str(storage), "minimum_plant": None if size is None else str(size),
            "witness": witness, "storage_floor": str(floor), "dark_window": dark,
            "plant_at_floor": str(first), "limiting_window_at_floor": limiting}


def quantity(value):
    if isinstance(value, bool) or not isinstance(value, (int, Fraction, str)):
        raise ValueError("Expected an integer, decimal or quoted fraction.")
    return Fraction(value)


def main():
    try:
        data = json.load(sys.stdin, parse_float=Fraction)
        days = [[(quantity(d), quantity(g)) for d, g in row] for row in data["days"]]
        print(json.dumps(describe(days, quantity(data["storage"])), indent=2))
    except (ValueError, TypeError, KeyError, ZeroDivisionError) as exc:
        raise SystemExit(f"Invalid input ({exc})") from exc


if __name__ == "__main__":
    main()
