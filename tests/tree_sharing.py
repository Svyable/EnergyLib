"""Finite regression for TreeSharing, independent of Lean."""
from itertools import combinations, product
trees = settings = cuts = under = 0
for n in range(2, 5):
    full = (1 << n) - 1
    edges = list(combinations(range(n), 2))
    for E in combinations(edges, n - 1):
        def reach(start, skip=-1):
            seen = 1 << start
            for _ in range(n):
                for k, (u, v) in enumerate(E):
                    if k != skip and ((seen >> u & 1) or (seen >> v & 1)):
                        seen |= (1 << u) | (1 << v)
            return seen
        if reach(0) != full:
            continue
        trees += 1
        F = [reach(u, k) for k, (u, _) in enumerate(E)]
        def split(g, A):
            return bool(g & A) and bool(g & ~A)
        def cross(e, A):
            u, v = e
            return bool((A >> u & 1) ^ (A >> v & 1))
        for g, h, b, c in product(range(1 << n), range(1 << n), range(3), range(3)):
            def demand(A):
                return split(g,A)*b + split(h,A)*c
            C = [demand(A) for A in F]
            settings += 1
            for A in range(1 << n):
                if sum(C[k] for k,e in enumerate(E) if cross(e,A)) < demand(A):
                    raise ValueError("cut sufficiency")
                cuts += 1
            for k,A in enumerate(F):
                cap = sum(C[i] for i,e in enumerate(E) if cross(e,A))
                if cap != C[k] or cap != demand(A):
                    raise ValueError("fundamental cut")
                if C[k] > 0:
                    under += 1
                    if cap - 1 >= demand(A):
                        raise ValueError("necessity")
if (trees, settings, cuts, under) != (20,38736,604224,59732):
    raise ValueError("coverage")
print(trees, settings, cuts, under)
