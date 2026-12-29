# SPDX-License-Identifier: 0BSD
import json,subprocess,numpy as np
from scipy.optimize import linprog
checked=0
for line in subprocess.check_output(['node','tests/oddvote.test.js','--lp'],text=True).splitlines():
 if not line.startswith('['): continue
 (b,q,s,D,H,p,V,t),stop,rows,opt=json.loads(line)
 costs={}
 for n in range(1,stop,2):
  j=np.arange(n+1)
  result=linprog(-(j>n/2).astype(float),A_eq=[np.ones(n+1),j,j*(j-1)],b_eq=[1,n*b/100,n*(n-1)*q/100],method='highs')
  checked+=1
  if result.status==2:continue
  assert result.success
  err=s/100-(1-2*s/100)*result.fun
  costs[n]=2*p*(D-H)+H*min(p,V*err)+n*t
 assert set(costs)==set(n for n,v,c in rows)
 assert all(abs(costs[n]-c)<1e-6 for n,v,c in rows)
 assert abs(costs[opt]-min(costs.values()))<1e-6
print(checked,'independent LPs checked')
