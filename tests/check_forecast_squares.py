# SPDX-License-Identifier: 0BSD
"""Enumerate balanced states first, then derive the demand they realize.

Run python3 tests/check_forecast_squares.py. Each directed ring includes
all ratings 0..2, all integral feasible flows and residuals in {-1,0,1}.
Only dispatches with identical ratings are compared. No Lean dependencies.
"""
from itertools import product


def states(cap):
    n = len(cap)
    for flow in product(*(range(c + 1) for c in cap)):
        imports = tuple(flow[i-1] - flow[i] for i in range(n))
        for r in product(range(-1, 2), repeat=n):
            if all((r[i] >= r[(i+1) % n] or flow[i] == cap[i]) and
                   (r[i] <= r[(i+1) % n] or flow[i] == 0) for i in range(n)):
                yield flow, r, imports, tuple(x+y for x, y in zip(r, imports))


def check(n):
    tight = strict = 0
    for cap in product(range(3), repeat=n):
        for first, second in product(states(cap), repeat=2):
            f, r, a, d = first
            g, s, b, e = second
            dr = [y-x for x, y in zip(r, s)]
            gap = correction = 0
            equal = True
            for i in range(n):
                jump = dr[(i+1) % n] - dr[i]
                term = jump * (g[i] - f[i])
                assert term >= 0
                correction += 2 * term
                gap += (e[i]-d[i])**2 - dr[i]**2 - (b[i]-a[i])**2
                if f[i] != g[i] and jump != 0:
                    equal = False
            assert gap == correction and (gap == 0) == equal
            if equal:
                tight += 1
            else:
                strict += 1
    return tight, strict


if __name__ == "__main__":
    for size, counts in [(2, (2268, 1116)), (3, (53844, 82632)), (4, (1556664, 4849500))]:
        result = check(size)
        assert result == counts
        print(size, "nodes", result[0], "tight", result[1], "strict")
