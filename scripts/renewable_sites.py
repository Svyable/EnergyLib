# SPDX-License-Identifier: 0BSD
"""Joint renewable plant, storage and site sizing with exact rational inputs."""
from fractions import Fraction as F
from functools import cache
import json
import sys

from renewable_sizing import describe, quantity, windows


def envelope(rows):
    """Lower limit on x and upper envelope of the lines B = D - G*x."""
    floor = F(0)
    intercepts = {F(0): F(0)}
    for demand, generation, credit, _ in rows:
        if not credit:
            if generation:
                floor = max(floor, F(demand, generation))
        else:
            intercepts[generation] = max(intercepts.get(generation, 0), demand)
    # As x increases, the binding yield G decreases. Remove any line
    # overtaken before it could become active, including at the left endpoint.
    segments = []
    for g, d in sorted(intercepts.items(), reverse=True):
        while segments:
            start, old_g, old_d = segments[-1]
            crossing = F(old_d - d, old_g - g)
            if crossing > start:
                break
            segments.pop()
        segments.append((crossing if segments else floor, g, d))
    return segments


def design(segments, p, a, q):
    """Minimize on each active segment by clipping the quadratic vertex."""
    best = None
    for j, (start, g, d) in enumerate(segments):
        x = max(start, (q * g - p) / (2 * a)) if a else start
        if j + 1 < len(segments):
            x = min(x, segments[j + 1][0])
        b = d - g * x
        candidate = p * x + a * x**2 + q * b, x, b
        if best is None or candidate < best:
            best = candidate
    return best


def solve(days, p, s, r, q, f):
    """Return the first optimal count, a limiting value, or a balance obstruction."""
    if min(p, q) <= 0 or min(s, r, f) < 0:
        raise ValueError("Require positive plant and battery prices and nonnegative other charges.")
    info = describe(days, 0)
    if info["status"] == "no finite design":
        return info
    segments = envelope(windows(days))
    if not f and r and segments[0][0] > 0:
        # Every finite solution has x>0. Splitting it again strictly improves it.
        cost, x, b = design(segments, p, s, q)
        return {"status": "unattained infimum", "infimum": str(cost),
                "limiting_plant": str(x), "limiting_storage": str(b),
                "excess_at_equal_split": f"({r*x**2})/n"}

    @cache
    def optimum(n):
        cost, x, b = design(segments, p, s + F(r, n), q)
        return cost + f * n, x, b

    # Interpolation gives a convex sequence of optimized costs. Search
    # for the first nonnegative forward difference, with no count cap.
    def falling(n):
        return optimum(n + 1)[0] < optimum(n)[0]

    lo, hi = 1, 1
    while falling(hi):
        lo, hi = hi + 1, 2 * hi
    while lo < hi:
        mid = (lo + hi) // 2
        if falling(mid):
            lo = mid + 1
        else:
            hi = mid
    n = lo
    cost, x, b = optimum(n)
    return {"status": "optimal", "sites": n, "plant": str(x), "per_site": str(x / n),
            "storage": str(b), "minimum_cost": str(cost),
            "storage_floor": info["storage_floor"],
            "neighbor_costs": {str(k): str(optimum(k)[0]) for k in (n - 1, n + 1) if k > 0}}


def main():
    try:
        data = json.load(sys.stdin, parse_float=F)
        days = [[(quantity(d), quantity(g)) for d, g in day] for day in data["days"]]
        keys = ("plant_price", "shared_quadratic", "site_quadratic", "storage_price", "site_fee")
        print(json.dumps(solve(days, *(quantity(data[k]) for k in keys)), indent=2))
    except (ValueError, TypeError, KeyError, ZeroDivisionError) as exc:
        raise SystemExit(f"Invalid input ({exc})") from exc


if __name__ == "__main__":
    main()
