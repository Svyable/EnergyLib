#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/PhasorAngle.lean (standard library only).

Angles are in turns, so a turn is 1 and the two limits read
  unwrap each end:       df / rate + err < 1/2   (err = reading error in radians / pi)
  subtract the readings: df / rate + err < 1/4
`flow_change` refuses settings outside the first limit. The checks do not use the Lean proof.
"""
from fractions import Fraction as F
import random


class OutOfDomain(ValueError):
    pass


def check_domain(df, rate, err, limit):
    for v in (df, rate, err):
        if not isinstance(v, (int, F)) or isinstance(v, bool):
            raise OutOfDomain("df, rate and err must be exact integers or fractions")
    if rate <= 0:
        raise OutOfDomain("report rate must be positive")
    if df < 0 or err < 0:
        raise OutOfDomain("df and err must be nonnegative")
    if F(df) / rate + err >= limit:
        raise OutOfDomain("beyond the limit")


def unwrap(readings):
    """Sum of nearest steps between consecutive readings, in turns."""
    return sum(((b - a + F(1, 2)) % 1 - F(1, 2) for a, b in zip(readings, readings[1:])), F(0))


def flow_change(b, y, z, df, rate, err):
    """Change in b * (angle difference), b per turn, with its error bound."""
    check_domain(df, rate, err, F(1, 2))
    if len(y) != len(z) or not y:
        raise OutOfDomain("the two records must be nonempty and of equal length")
    # err turns-of-half: a reading error of e radians is e / (2 pi) = err / 2 turns.
    return b * (unwrap(y) - unwrap(z)), 2 * abs(b) * F(err)


def signals(rng, step, n):
    x = [F(rng.randint(-9, 9), 7)]
    for _ in range(n):
        x.append(x[-1] + step * F(rng.choice((-6, 6, rng.randint(-6, 6))), 6))
    return x


def read(rng, x, noise):
    return [(v + noise * F(rng.choice((-6, 6, rng.randint(-6, 6))), 6)) % 1 for v in x]


def refused(reason, *args):
    try:
        flow_change(*args)
    except OutOfDomain as e:
        assert reason in str(e), (args, e)
        return
    raise AssertionError(("accepted", args))


def main():
    rng = random.Random(20270101)
    separate = subtracted = 0
    for _ in range(4000):
        rate = rng.choice((1, 2, 10, 25, 30, 50, 60))
        df, err = rate * F(rng.randint(0, 59), 120), F(rng.randint(0, 59), 120)
        if df / rate + err >= F(1, 2):
            continue
        b, step, noise, n = F(rng.choice((-7, 1, 12))), df / rate, err / 2, rng.randint(1, 30)
        x, w = signals(rng, step, n), signals(rng, step, n)
        y, z = read(rng, x, noise), read(rng, w, noise)
        true = b * ((x[-1] - w[-1]) - (x[0] - w[0]))
        got, bound = flow_change(b, y, z, df, rate, err)
        assert abs(got - true) <= bound
        separate += 1
        if df / rate + err < F(1, 4):
            d = b * unwrap([p - q for p, q in zip(y, z)])
            assert abs(d - true) <= bound
            subtracted += 1
    assert separate > 500 and subtracted > 200

    # One report per second, 0.3 Hz, 1.8 degrees: two exact scenarios for which the raw difference of
    # the readings is identical while the two angle differences part by one turn every report.
    step, noise = F(3, 10), F(1, 200)
    n = 40
    up = [F(k, 4) for k in range(n + 1)]      # one end gains 1/4 turn per report, the other loses it
    down = [-v for v in up]
    assert all(abs(b - a) <= step for a, b in zip(up, up[1:]))
    first = [(p - q) % 1 for p, q in zip(up, down)]
    second = [(p - q) % 1 for p, q in zip(down, up)]
    assert first == second
    assert (up[-1] - down[-1]) - (down[-1] - up[-1]) == n
    # The separate records still tell them apart.
    got, bound = flow_change(1, [v % 1 for v in up], [v % 1 for v in down], step, 1, 2 * noise)
    assert abs(got - (up[-1] - down[-1])) <= bound == F(1, 50)

    refused("beyond the limit", 1, [0, 0], [0, 0], F(1, 2), 1, 0)          # the tie itself
    refused("beyond the limit", 1, [0, 0], [0, 0], F(3, 10), 1, F(18, 10))  # degrees passed as err
    refused("rate", 1, [0], [0], 0, 0, 0)
    refused("nonnegative", 1, [0], [0], F(-1, 9), 1, 0)
    refused("exact", 1, [0], [0], 0.1, 1, 0)
    refused("equal length", 1, [0, 0], [0], 0, 1, 0)
    refused("nonempty", 1, [], [], 0, 1, 0)
    print(separate, "settings with separate unwrapping,", subtracted, "also by difference; refusals ok")


if __name__ == "__main__":
    main()
