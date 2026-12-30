# SPDX-License-Identifier: 0BSD
"""Cross-check the actual offline solver against a different LP with explicit battery states."""
from pathlib import Path
from random import Random
import subprocess, json
import numpy as np
from scipy.optimize import linprog

def reference(data,warn):
    day,night,limit,*town=data
    # After retirement variables, each path-hour has two pairs (import, ending stock).
    bounds=[(0,town[0]),(0,town[5])]
    A=[]; b=[]
    for s in range(2):
        for t in range(2):
            j=2+8*s+4*t
            row=np.zeros(18)
            row[j]=row[j+2]=1
            A.append(row); b.append([day,night][t])
            for i in range(2):
                f,l,d,c,k=town[i*5:i*5+5]
                bounds.extend([(0,k if not t else 0 if s==i else min(limit,k)),(0,c)])
                q=j+2*i
                row=np.zeros(18)
                row[i]=1
                row[q:q+2]=[-1,1]
                if t: row[q-3]=-1
                A.append(row); b.append(f-[l,d][t])
    E=np.eye(18)[2:6]-np.eye(18)[10:14]
    r=linprog([-1,-1]+[0]*16,A,b,None if warn else E,None if warn else np.zeros(4),bounds,method='highs')
    if r.status==2: return None
    assert r.success
    return -r.fun

rng=Random(82)
cases=[[rng.randint(0,1400),rng.randint(0,800),rng.randint(0,800)]+
       [rng.randint(0,k) for k in [600,400,500,600,800]*2] for _ in range(600)]
js=Path('docs/warnings/index.html').read_text().split('<script>')[1].split('const el=id')[0]
js+="""
console.log(JSON.stringify(JSON.parse(require('fs').readFileSync(0,'utf8')).flatMap(a=>
 [false,true].map(w=>{const o=solve(a.map(BigInt),w);return o?Number(o.x[0]+o.x[1])/Number(o.den):null}))))
"""
actual=json.loads(subprocess.check_output(['node','-e',js],input=json.dumps(cases),text=True))
for j,x in enumerate(actual):
    expected=reference(cases[j//2],j%2)
    assert x==expected or (None not in (x,expected) and abs(x-expected)<1e-7),(j,x,expected)
assert len(actual)==1200
print('PASS',len(actual),'HiGHS checks including',actual.count(None),'infeasible')
