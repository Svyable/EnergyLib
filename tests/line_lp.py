# SPDX-License-Identifier: 0BSD
"""Independent check via explicit flow variables, without cut constraints."""
import json
from pathlib import Path
import random
import subprocess
from scipy.optimize import linprog

rng = random.Random(82)
cases = []
for k in range(140):
    n = 2 + k % 7
    states = []
    for w in range(1 + k % 5):
        d = [rng.randrange(-12, 14) for _ in range(n)]
        L = [[rng.randrange(1, 14) if i != j and rng.random() < .33 else 0
              for j in range(n)] for i in range(n)]
        if k % 2 == 0:
            for i in range(n - 1):
                L[n - 1][i] = max(L[n - 1][i], d[i])
        states.append(dict(d=d, L=L))
    cases.append([states, 0, n-1, rng.randrange(0, 19), rng.randrange(0, 12),
                  rng.randrange(0, 16), rng.randrange(0, 30), rng.randrange(0, 30)])

src = Path('docs/line/index.html').read_text()
js = src[src.index('function analyze('):src.index('const $=')] + """
const models=JSON.parse(require('node:fs').readFileSync(0,'utf8'))
console.log(JSON.stringify(models.map(x=>analyze(...x))))
"""
results = json.loads(subprocess.run(['node', '-e', js], input=json.dumps(cases),
                                    text=True, capture_output=True, check=True).stdout)
solves = 0
blocked = 0
for (states, a, b, p, q, fee, cap, trial), result in zip(cases, results):
    n = len(states[0]['d'])
    edges = [(w, i, j, row[j]) for w, state in enumerate(states)
             for i, row in enumerate(state['L']) for j in range(n)
             if row[j] or (i, j) == (a, b)]
    # First two variables are storage and line addition. Others are outage flows.
    A, rhs = [], []
    for w, state in enumerate(states):
        for i, need in enumerate(state['d']):
            A.append([-int(i == b), 0] + [int(w == u) * (int(i == s) - int(i == t))
                                          for u, s, t, _ in edges])
            rhs.append(-need)
    for e, (_, i, j, capacity) in enumerate(edges):
        if (i, j) == (a, b):
            A.append([0, -1] + [int(k == e) for k in range(len(edges))])
            rhs.append(capacity)
    limits = [(0, None if (i, j) == (a, b) else lim) for _, i, j, lim in edges]
    def solve(price, rate, bounds):
        return linprog([price, rate]+[0]*len(edges), A_ub=A, b_ub=rhs,
                       bounds=[(0, None), bounds]+limits, method='highs')
    no_line = solve(1, 0, (0, 0))
    purchase = solve(p, q, (0, cap))
    offer = solve(1, 0, (trial, trial))
    solves += 3
    if 'blocked' in result:
        assert all(s.status == 2 for s in (no_line, purchase, offer))
        blocked += 1
    else:
        assert all(s.success for s in (no_line, purchase, offer))
        assert abs(no_line.fun-result['base']) < 1e-7
        assert abs(offer.fun-result['quote']['storage']) < 1e-7
        assert abs(min(no_line.fun*p, fee+purchase.fun)-result['choice']['bill']) < 1e-7
print(solves, 'HiGHS solves on', len(cases), 'networks including', blocked, 'blocked')
