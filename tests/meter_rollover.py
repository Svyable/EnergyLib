#!/usr/bin/env python3
# SPDX-License-Identifier: 0BSD
"""Exact control for Bridges/MeterRollover.lean (standard library only).

`energy_used` recovers the energy since the first reading from a register that rolls over, with its
error bound. It refuses settings outside the theorem's hypotheses. `loss_rate` is the closed formula
for what no method can avoid beyond the limit. The checks do not use the Lean proof: the formula is
compared with a search through all pairs of records that read the same.
"""
from fractions import Fraction as F
import math
import random


class OutOfDomain(ValueError):
    pass


def check_domain(register, low, high, hours, err):
    for v in (register, low, high, hours, err):
        if not isinstance(v, (int, F)) or isinstance(v, bool):
            raise OutOfDomain("use exact integers or fractions")
    if register <= 0 or hours <= 0:
        raise OutOfDomain("register size and hours must be positive")
    if low > high:
        raise OutOfDomain("the lowest power is above the highest")
    if err < 0:
        raise OutOfDomain("the reading error must be nonnegative")


def energy_used(readings, register, low, high, hours, err):
    """Energy in kWh since the first reading, and a bound on its error."""
    check_domain(register, low, high, hours, err)
    if (high - low) * hours + 4 * err >= register:
        raise OutOfDomain("beyond the limit")
    if not readings:
        raise OutOfDomain("no readings")
    middle, half, total = F(low + high) / 2 * hours, F(register) / 2, F(0)
    for a, b in zip(readings, readings[1:]):
        total += (b - a - middle + half) % register - half + middle
    return total, 2 * err


def loss_rate(register, low, high, hours, err):
    """kWh per reading by which the best method can be wrong in the long run."""
    check_domain(register, low, high, hours, err)
    spread = F(high - low) * hours
    if 4 * err >= register:
        return spread / 2
    q = 1
    while (q * spread / register) % 1 >= 1 - 4 * F(err) / register:
        q += 1
    return register * F(math.floor(q * spread / register), 2 * q)


def widest_gap(register, spread, twice_err, n):
    """Largest energy gap after n readings between two records that can read the same (integers)."""
    allowed = lambda d: min(d % register, -d % register) <= twice_err
    best = 0
    # The gap is measured from the first reading, so every admissible first offset is tried.
    for first in range(-twice_err, twice_err + 1):
        reach = {first}
        for _ in range(n):
            top = max(reach)
            reach = {d for r in reach for d in range(r - spread, r + spread + 1)
                     if d > top - register - spread and allowed(d)}
        best = max(best, max(reach) - first)
    return best


def refused(reason, *args):
    try:
        energy_used(*args)
    except OutOfDomain as e:
        assert reason in str(e), (args, e)
        return
    raise AssertionError(("accepted", args))


def main():
    rng = random.Random(20270101)
    followed = 0
    for _ in range(4000):
        register, hours = F(rng.randint(1, 400), 4), F(rng.randint(1, 8), 4)
        low = F(rng.randint(-40, 40))
        high, err = low + F(rng.randint(0, 200), 3), F(rng.randint(0, 20), 7)
        if (high - low) * hours + 4 * err >= register:
            continue
        x = [F(rng.randint(-99, 99), 5)]
        for _ in range(rng.randint(1, 30)):
            x.append(x[-1] + (low + (high - low) * F(rng.choice((0, 6, rng.randint(0, 6))), 6)) * hours)
        y = [(v + err * F(rng.choice((-6, 6, rng.randint(-6, 6))), 6)) % register for v in x]
        got, bound = energy_used(y, register, low, high, hours, err)
        assert abs(got - (x[-1] - x[0])) <= bound
        followed += 1
    assert followed > 500

    lost = 0
    for register in range(3, 9):
        for spread in range(0, 2 * register + 1):
            for twice_err in range(0, (register + 1) // 2 + 1):
                rate = loss_rate(register, 0, spread, 1, F(twice_err, 2))
                blind = 2 * twice_err >= register
                for n in (1, 2, 3, 5, 9):
                    gap = widest_gap(register, spread, twice_err, n)
                    if blind:
                        assert gap == n * spread
                    else:
                        # Twice the best error is the gap, and it is 2 n * rate up to one register.
                        assert 0 <= gap - 2 * n * rate <= register, (register, spread, twice_err, n)
                assert (rate == 0) == (spread == 0 or spread + 2 * twice_err < register)
                lost += rate > 0
    assert lost > 100

    # A 16-bit register of watt-hours holds 65.536 kWh. An idle site and one that draws 65.536 kW
    # give the same reading every hour. Every half hour they do not.
    register, err = F(65536, 1000), F(1, 2000)
    idle, busy = [F(0)] * 49, [register * k for k in range(49)]
    assert [v % register for v in idle] == [v % register for v in busy]
    assert (busy[-1] - idle[-1]) / 2 == 48 * loss_rate(register, 0, 100, 1, err) == 48 * F(32768, 1000)
    half = [register / 2 * k for k in range(97)]
    got, bound = energy_used([v % register for v in half], register, 0, 100, F(1, 2), err)
    assert got == half[-1] and bound == F(1, 1000)
    assert loss_rate(register, 0, 100, F(1, 2), err) == 0
    assert loss_rate(register, -100, 100, F(1, 2), err) > 0

    refused("beyond the limit", [0, 0], register, 0, 100, 1, err)
    refused("beyond the limit", [0, 0], 100, 0, 100, 1, 0)           # the tie itself
    refused("beyond the limit", [0, 0], register, 0, 100000, F(1, 2), err)  # watts passed as kW
    refused("positive", [0, 0], register, 0, 1, 0, 0)
    refused("nonnegative", [0, 0], register, 0, 1, 1, F(-1, 9))
    refused("lowest power", [0, 0], register, 2, 1, 1, 0)
    refused("exact", [0, 0], register, 0, 0.5, 1, 0)
    refused("no readings", [], register, 0, 1, 1, 0)
    print(followed, "records followed below the limit,", lost, "lossy settings match the search; refusals ok")


if __name__ == "__main__":
    main()
