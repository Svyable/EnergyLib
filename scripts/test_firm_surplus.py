# SPDX-License-Identifier: 0BSD
"""Run with python3 scripts/test_firm_surplus.py."""

from fractions import Fraction as F
from itertools import combinations_with_replacement, product
import unittest

from firm_surplus import firm_surplus


def survives(days, cap, inp, out, ec, ed, load):
    """Independent replay of all reachable boundary states, on a finite rational lattice."""
    todo, seen = [cap], {cap}
    while todo:
        start = todo.pop()
        for row in days:
            state = start
            for g in row:
                if g >= load:
                    state = min(cap, state + ec * min(inp, g - load))
                else:
                    if load - g > out:
                        return False
                    state -= (load - g) / ed
                    if state < 0:
                        return False
            if state not in seen:
                seen.add(state)
                todo.append(state)
    return True


class FirmSurplusTest(unittest.TestCase):
    def test_switch(self):
        early, late = [6, 0], [0, 6]
        for row in (early, late):
            self.assertEqual(firm_surplus([row], 3, 4, 3, "1/2")[0], 2)
        self.assertEqual(firm_surplus([early, late], 3, 4, 3, "1/2"),
                         (F(3, 2), "switch", ((0, 1, 2), (1, 0, 1))))
        self.assertEqual(firm_surplus([early, late], 30, 2, 3, "1/2")[0], 1)

    def test_limits(self):
        self.assertEqual(firm_surplus([[6, 0]], 9, 6, 6, "1/2", "1/2")[:2], (F(6, 5), "balance"))
        self.assertEqual(firm_surplus([[8, 0, 0, 8]], 3, 8, 8)[:2], (F(3, 2), "within"))
        self.assertEqual(firm_surplus([[4, 0]], 4, 4, 1)[:2], (1, "output"))
        self.assertEqual(firm_surplus([["0.1", 6]], 0, 4, 1)[0], F(1, 10))
        self.assertEqual(firm_surplus([[0]], 10, 10, 10)[0], 0)

    def test_invalid(self):
        for days in ([], [[]], [[1, 2], [3]], [[-1]]):
            with self.assertRaises(ValueError):
                firm_surplus(days, 1, 1, 1)
        for params in ((-1, 1, 1, 1, 1), (1, 1, 1, 0, 1), (1, 1, 1, 1, 2)):
            with self.assertRaises(ValueError):
                firm_surplus([[1]], *params)

    def test_exhaustive(self):
        # 45 menus × 27 rating triples × 4 efficiency pairs. Over these
        # integers every affine cut, doubled, has integral coefficients and
        # slope magnitude ≤ 2 × 4 slots × 2 = 16. Thus if a larger load is
        # feasible, the next rational of denominator ≤ 16 must also work.
        for days in combinations_with_replacement(product(range(3), repeat=2), 2):
            for ratings in product(range(3), repeat=3):
                for eff in product((F(1), F(1, 2)), repeat=2):
                    case = (days, *ratings, *eff)
                    load, kind, windows = firm_surplus(*case)
                    self.assertLessEqual(load.denominator, 16, case)
                    higher = min(F(int(load * d) + 1, d) for d in range(1, 17))
                    self.assertTrue(survives(*case, load), case)
                    self.assertFalse(survives(*case, higher), case)
                    # The reported window must itself rule out every increase.
                    cap, inp, out = ratings
                    ec, ed = eff
                    values = [g for d, i, j in windows for g in days[d][i:j]]
                    if kind == "output":
                        self.assertEqual(values, [load - out], case)
                    else:
                        state = 0 if kind == "balance" else cap
                        for g in values:
                            if g >= load:
                                state += ec * min(inp, g - load)
                            else:
                                state -= (load - g) / ed
                        self.assertEqual(state, 0, case)
                        self.assertLessEqual(min(values), load, case)


if __name__ == "__main__":
    unittest.main()
