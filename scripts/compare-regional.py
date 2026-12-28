# SPDX-License-Identifier: 0BSD
"""Cross-check the actual offline solver against a different LP with explicit grid powers."""
from pathlib import Path
from random import Random
import subprocess, json
import numpy as np
from scipy.optimize import linprog

def reference(fleet, paths):
    # kW, hours, kWh. One signed line and two (charge, discharge, ending stock) triples per interval.
    n = 2+7*sum(map(len, paths))
    c=np.zeros(n)
    c[:2]=-1
    bounds=[(0,f[0]) for f in fleet]
    A=[]; b=[]; E=[]; rhs=[]
    j=2
    for path in paths:
        for t,(h,d0,g0,d1,g1,k) in enumerate(path):
            bounds.append((-k,k))
            for i,(f,C,B,R,I,P,ec,ed,rho) in enumerate(fleet):
                bounds.extend([(0,I),(0,P),(R,C)])
                q=j+1+3*i
                row=np.zeros(n)
                row[i]=1
                row[j]=1-2*i
                row[q:q+2]=[1,-1]
                A.append(row)
                b.append(f+(g1 if i else g0)-(d1 if i else d0))
                eq=np.zeros(n)
                eq[q:q+3]=[-h*ec/100,h*100/ed,1]
                if t:
                    eq[q+2-7]=-rho/100
                E.append(eq)
                rhs.append(0 if t else B*rho/100)
            j+=7
    result=linprog(c,A,b,E,rhs,bounds,method='highs')
    assert result.status in [0,2], result
    return None if result.status==2 else -result.fun

rng=Random(65065)
def case(j):
    r=rng.randint
    fleet=[]
    for _ in range(2):
        cap=r(0,18);initial=r(0,cap)
        fleet.append([r(4,18),cap,initial,r(0,initial),r(0,12),r(0,12),r(65,100),r(65,100),rng.choice([0,80,95,100,100])])
    T=1+j%4
    paths=[[[rng.choice([.25,.5,1,2]),r(0,18),r(0,14),r(0,18),r(0,14),rng.choice([0,0,3,8,20])] for _ in range(T)] for _ in range(1+j%2)]
    return fleet,paths

cases=[case(j) for j in range(1200)]
src=Path('docs/regional/index.html').read_text().split('<script>')[1].split('const el=id')[0]
src+="""
const cases=JSON.parse(require('fs').readFileSync(0,'utf8'))
console.log(JSON.stringify(cases.map(([f,ps])=>solve(f.map(row=>row.map((v,i)=>BigInt(i<6?v*100:v))),ps.map(path=>path.map(row=>row.map(v=>BigInt(v*100)))))?.total??null)))
"""
answers=json.loads(subprocess.run(['node','-e',src],input=json.dumps(cases),capture_output=True,text=True,check=True,timeout=120).stdout)
assert len(answers)==len(cases)
for j,(a,instance) in enumerate(zip(answers,cases)):
    b=reference(*instance)
    assert (a is None and b is None) or (a is not None and b is not None and abs(a-b)<1e-7),(j,a,b,instance)
print('PASS',len(cases),'including',answers.count(None),'infeasible cases')
