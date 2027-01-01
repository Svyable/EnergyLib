# SPDX-License-Identifier: 0BSD
"""Exact firm load from surplus profiles that can follow each other in any order.

Each slot is one hour. Use integers or rational strings, e.g.
python3 scripts/firm_surplus.py --day 6 0 --day 0 6 --capacity 3 --input 4 \
    --output 3 --charge 1/2 --discharge 1

Full start, no leakage, direct supply first, optional charging, no imports.
The output certifies the mathematical model only. This script is separate
from Lean and does not verify forecasts or hardware.
"""

import argparse
import json
from fractions import Fraction
from itertools import accumulate


def firm_surplus(days, capacity, input_kw, output_kw, charge_eff=1, discharge_eff=1):
    """Return (max kW as a Fraction, binding constraint, zero-based windows).

    A window (day index, start, stop) includes start and excludes stop.
    'output' binds at load = generation + output rating. 'balance' binds at
    zero daily net. For 'within' and 'switch', the net over the listed
    window(s) exactly depletes usable capacity.
    """
    days = [list(map(Fraction, day)) for day in days]
    if not days or not days[0] or any(len(row) != len(days[0]) for row in days):
        raise ValueError("provide nonempty days of equal length")
    cap, inp, out, ec, ed = map(Fraction, (capacity, input_kw, output_kw, charge_eff, discharge_eff))
    g0, d0, t0 = min((g, d, t) for d, row in enumerate(days) for t, g in enumerate(row))
    if min(g0, cap, inp, out) < 0 or not (0 < ec <= 1 and 0 < ed <= 1):
        raise ValueError("use nonnegative generation and ratings, efficiencies in (0, 1]")

    def net(g, load):
        return ec * min(inp, max(0, g - load)) - max(0, load - g) / ed

    def violation(load):
        # One scan suffices. The worst suffix and prefix can come from different days.
        suffix = prefix = (0, None)
        for d, row in enumerate(days):
            p = list(accumulate((net(g, load) for g in row), initial=0))
            if p[-1] < 0:
                return "balance", ((d, 0, len(row)),)
            peak = 0
            for j in range(1, len(p)):
                if p[j] > p[peak]:
                    peak = j
                if p[peak] - p[j] > cap:
                    return "within", ((d, peak, j),)
                if -p[j] > prefix[0]:
                    prefix = (-p[j], (d, 0, j))
            if p[peak] - p[-1] > suffix[0]:
                suffix = (p[peak] - p[-1], (d, peak, len(row)))
        if suffix[0] + prefix[0] > cap:
            return "switch", (suffix[1], prefix[1])
        return None

    upper = g0 + out
    cut = violation(upper)
    if cut is None:
        return upper, "output", ((d0, t0, t0 + 1),)

    # Locate the last feasible breakpoint. Every individual inequality is
    # affine between successive breakpoints, even if the worst window changes.
    points = sorted({Fraction(0), upper} | {
        x for row in days for g in row for x in (g - inp, g) if 0 < x < upper
    })
    lo, hi = 0, len(points) - 1
    while hi - lo > 1:
        mid = (lo + hi) // 2
        trial = violation(points[mid])
        if trial is None:
            lo = mid
        else:
            hi = mid
            cut = trial

    # A violated window gives a strict improvement to the upper bound.
    # Its root rules out every higher load and that window cannot fail
    # again. There are finitely many windows, so this terminates exactly.
    low, high = points[lo], points[hi]
    while True:
        kind, windows = cut

        def slack(load):
            return (0 if kind == "balance" else cap) + sum(
                net(g, load) for d, start, stop in windows for g in days[d][start:stop]
            )

        a, b = slack(low), slack(high)
        high = low + (high - low) * a / (a - b)
        cut = violation(high)
        if cut is None:
            return high, kind, windows


def main():
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--day", action="append", nargs="+", required=True,
                        help="hourly surplus kW, repeat per day")
    parser.add_argument("--capacity", required=True, help="usable kWh")
    parser.add_argument("--input", required=True, help="charge rating kW")
    parser.add_argument("--output", required=True, help="discharge rating kW")
    parser.add_argument("--charge", default="1", help="charge efficiency")
    parser.add_argument("--discharge", default="1", help="discharge efficiency")
    args = parser.parse_args()
    try:
        load, kind, windows = firm_surplus(args.day, args.capacity, args.input, args.output,
                                           args.charge, args.discharge)
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))
    print(json.dumps({"firm_kW": str(load), "binding": kind, "windows_day_start_stop": windows}))


if __name__ == "__main__":
    main()
