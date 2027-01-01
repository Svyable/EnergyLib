# SPDX-License-Identifier: 0BSD
"""Exact sparse checks mirroring EnergyLib.Planning.Network. Python is not trusted by Lean."""
from fractions import Fraction as Q


def verify(net, use, rating, demand, capital, operating, x, f, p, q):
    """Return (cost, lower bound, coefficient visits). Reject bad signs or local inequalities.

    Use exact rational dictionaries. The keys of p, q, x and f define the
    balance, engineering-limit, investment and activity indices respectively.
    Entries are (row, column, coefficient). Duplicate entries add.
    """
    def require(condition, message):
        if not condition:
            raise ValueError(message)

    def exact(a):
        return type(a) in (int, Q)

    require(p.keys() == demand.keys() and x.keys() == capital.keys()
            and f.keys() == operating.keys(), "inconsistent index sets")
    for vector in (x, f, p, q, demand, capital, operating):
        require(all(exact(a) for a in vector.values()), "inexact value")
    for vector in (x, f, p, q):
        require(all(a >= 0 for a in vector.values()), "negative decision or price")

    visits = 0

    def accumulate(entries, column, row):
        nonlocal visits
        primal, dual = dict.fromkeys(row, 0), dict.fromkeys(column, 0)
        for i, j, a in entries:
            require(exact(a) and i in row and j in column, "invalid coefficient")
            primal[i] += a * column[j]
            dual[j] += a * row[i]
            visits += 2
        return primal, dual

    delivered, revenue = accumulate(net, f, p)
    used, charge = accumulate(use, f, q)
    available, value = accumulate(rating, x, q)
    require(all(delivered[n] >= demand[n] for n in p), "energy balance")
    require(all(used[c] <= available[c] for c in q), "equipment rating")
    require(all(value[a] <= capital[a] for a in x), "asset overvaluation")
    require(all(revenue[e] <= operating[e] + charge[e] for e in f), "activity overvaluation")
    bill = sum(x[a]*capital[a] for a in x) + sum(f[e]*operating[e] for e in f)
    floor = sum(p[n]*demand[n] for n in p)
    require(floor <= bill, "gap identity violated")
    return bill, floor, visits


def ring(pairs):
    """Synthetic connected alternating west/east ring with two possible nights.

    Each source serves two destinations. A line may send at most half its
    rating in the 97% band, then uses the 93% band. Both share the rating.
    Charging uses 90% conversion. Lost capacity is 0.00009 per kWh charged.
    Night branches share the same charge, have different retention, and the
    second loses a standby generator. Operating prices include branch weights.
    """
    if pairs < 2:
        raise ValueError("at least two pairs required")
    net, use, rating = [], [], []
    demand, capital, operating, x, f, p, q = {}, {}, {}, {}, {}, {}, {}

    def node(key, price, load=0):
        p[key], demand[key] = price, load

    def asset(key, size, price):
        x[key], capital[key] = size, price

    def activity(key, amount, price):
        f[key], operating[key] = amount, price

    def limit(key, price, owner, ratio=1):
        q[key] = price
        rating.append((key, owner, ratio))

    for i in range(pairs):
        west, east = ("west", i), ("east", i)
        node(west, 4)
        node(east, 6)
        gen = ("plant", i)
        asset(gen, 100, 3)
        limit(gen, 3, gen)
        activity(gen, 100, 1)
        net.append((west, gen, 1))
        use.append((gen, gen, 1))
        for j in (i, (i+1) % pairs):
            line, band = ("line", i, j), ("band", i, j)
            asset(line, 50, Q(3, 2))
            limit(line, Q(138, 100), line)
            limit(band, Q(24, 100), line, Q(1, 2))
            for efficiency in (97, 93):
                send = ("send", i, j, efficiency)
                activity(send, 25, Q(1, 5))
                net.extend([(west, send, -1), (("east", j), send, Q(efficiency, 100))])
                use.append((line, send, 1))
                if efficiency == 97:
                    use.append((band, send, 1))
        cell, charge = ("cell", i), ("charge", i)
        asset(cell, Q(1710171, 20000), 2)
        limit(cell, 2, cell)
        activity(charge, 95, Q(21882, 100000))
        net.append((east, charge, -1))
        use.extend([(cell, charge, Q(9, 10)), (cell, charge, Q(9, 100000))])
        for r in (99, 98):
            stock, load = ("stock", i, r), ("load", i, r)
            stock_price = Q(9*99, 2*r)
            withdrawn = 95 * Q(9*r, 1000)
            node(stock, stock_price)
            node(load, (stock_price + Q(9, 20))*Q(10, 9), withdrawn * Q(9, 10))
            discharge = ("discharge", i, r)
            activity(discharge, withdrawn, Q(9, 20))
            net.extend([(stock, charge, Q(9*r, 1000)), (stock, discharge, -1),
                        (load, discharge, Q(9, 10))])
            # A common optional backup plant. No available output on the failed branch.
            backup, run = ("backup", i), ("run", i, r)
            asset(backup, 0, 4)
            activity(run, 0, 3)
            limit(run, p[load]-3, backup, int(r == 99))
            use.append((run, run, 1))
            net.append((load, run, 1))
    return net, use, rating, demand, capital, operating, x, f, p, q


def regression():
    case = ring(2)
    for index, key, delta, reason in [
        (6, ("cell", 0), -1, "equipment rating"),
        (7, ("plant", 0), -1, "energy balance"),
        (8, ("east", 0), 1, "activity overvaluation"),
        (9, ("plant", 0), 1, "asset overvaluation"),
        (7, ("run", 0, 98), 1, "equipment rating"),
        (8, ("east", 0), -7, "negative decision or price"),
        (4, ("cell", 0), 0.01, "inexact value"),
    ]:
        old = case[index][key]
        case[index][key] += delta
        try:
            verify(*case)
        except ValueError as err:
            if str(err) != reason:
                raise
        else:
            raise AssertionError(reason)
        finally:
            case[index][key] = old
    case[6]["cell", 0] += 1
    bill, floor, _ = verify(*case)
    if bill-floor != 2:
        raise AssertionError("incorrect positive gap")
    for pairs in (41, 410, 4100):
        data = ring(pairs)
        bill, floor, visits = verify(*data)
        if bill != floor or visits != 2*sum(map(len, data[:3])):
            raise AssertionError("benchmark mismatch")
        print(2*pairs, "regions", len(data[6]), "assets", len(data[7]), "activities",
              visits, "coefficient visits", bill, "exact minimum")


if __name__ == "__main__":
    regression()
