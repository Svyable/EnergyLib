# SPDX-License-Identifier: 0BSD
"""Exact integer-tick decoder for EnergyLib.Grid.noisy_island_count.

Assumes balanced grid probes and no distinct residual strictly inside
the window. Neither assumption can be certified from the readings alone.
"""
from itertools import product


def decode(readings, step, errors):
    """Return the tie count under certified nonnegative absolute error bounds."""
    u, v, w = readings
    a, b, c = errors
    if step <= 0 or min(errors) < 0 or 2 * max(a + b, b + c) >= step:
        raise ValueError("uncertified error budget")
    left = (2 * (u - v) + step) // (2 * step)
    right = (2 * (v - w) + step) // (2 * step)
    if (left < right or right < 0 or abs(u - v - left * step) > a + b
            or abs(v - w - right * step) > b + c):
        raise ValueError("inconsistent drops")
    return left - right


def probes(needs):
    return tuple(sum(max(0, x - b) for x in needs) for b in (0, 8, 16))


if __name__ == "__main__":
    checked = misses = 0
    for needs in product((-4, 0, 8, 16, 17, 23, 24, 32), repeat=3):
        x, y, z = probes(needs)
        for a, b, c in product(range(-3, 4), repeat=3):
            if abs(b) + max(abs(a), abs(c)) >= 4:
                continue
            u, v, w = x + a, y + b, z + c
            count = needs.count(8)
            assert decode((u, v, w), 8, (abs(a), abs(b), abs(c))) == count
            misses += abs(u - 2*v + w - 8*count) > 4
            checked += 1
    assert (checked, misses) == (60928, 10240)
    common = (26, 14, 6)
    for needs in ((8, 20), (0, 24)):
        assert all(abs(x - y) == 2 for x, y in zip(probes(needs), common))
    try:
        decode(common, 8, (2, 2, 2))
    except ValueError:
        pass
    else:
        raise AssertionError("ambiguous quarter-step report accepted")
    print(f"PASS: {checked} noisy counts, {misses} strict direct misses, boundary rejected")
