# SPDX-License-Identifier: 0BSD
"""Solve small foresight games by exhaustive search and compare the closed form.

The operator and the future move in turn on a finite grid. Nothing here uses
the barriers or the formula from the Lean proof except in the final comparison.
Run: python3 tests/check_foresight.py
"""
from functools import lru_cache
from itertools import product


def game(G, p, q, H, scale=2):
    """Least worst-case miss with H periods of foresight, over H + 3 periods."""
    last, top, P, Q = H + 3, G * scale, p * scale, q * scale
    grid = range(top + 1)
    marks = sorted({0, top // 2, top})
    bands = [(a, b) for a in marks for b in marks if a <= b]

    def reach(old, band):  # states a clairvoyant operator could occupy next
        return frozenset(y for y in grid if band[0] <= y <= band[1]
                         and any(x - Q <= y <= x + P for x in old))

    def miss(x, band):
        return max(0, band[0] - x, x - band[1])

    @lru_cache(None)
    def after(t, x, seen, states):
        if t == last:
            return 0
        worst = 0
        for b in ([None] if t + H + 1 > last else bands):
            view, now = seen, states
            if b is not None:
                now = reach(states, b)
                if not now:  # perfect foresight would fail too
                    continue
                view = seen + (b,)
            worst = max(worst, min(max(miss(y, view[0]), after(t + 1, y, view[1:], now))
                                   for y in range(max(0, x - Q), min(top, x + P) + 1)))
        return worst

    worst = 0
    for view in product(bands, repeat=H + 1):
        states = frozenset(y for y in grid if view[0][0] <= y <= view[0][1])
        for b in view[1:]:
            states = reach(states, b)
        if states:
            worst = max(worst, min(max(miss(x, view[0]), after(0, x, view[1:], states))
                                   for x in grid))
    return worst / scale


def solvable(bands, p, q, G):
    states = set(range(bands[0][0], bands[0][1] + 1))
    for lo, hi in bands[1:]:
        states = {y for y in range(lo, hi + 1) if any(x - q <= y <= x + p for x in states)}
    return bool(states)


def windows_certify(G, p, q, W, last):
    marks = sorted({0, G // 2, G})
    bands = [(a, b) for a in marks for b in marks if a <= b]
    return all(solvable(t, p, q, G) for t in product(bands, repeat=last + 1)
               if all(solvable(t[a:a + W + 1], p, q, G) for a in range(last - W + 1)))


def main():
    games = tests = 0
    for G, p, q, H in product((2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)):
        assert game(G, p, q, H) == max(0, (G - (p + q) * (H + 1)) / 2), (G, p, q, H)
        games += 1
    for G, p, q, W in product((2, 4), (0, 1, 2), (0, 1, 2), (0, 1, 2)):
        want = G <= p * (W + 1) and G <= q * (W + 1)
        assert windows_certify(G, p, q, W, W + 2) == want, (G, p, q, W)
        tests += 1
    print(f"PASS {games} games and {tests} window tests solved by exhaustive search")


if __name__ == "__main__":
    main()
