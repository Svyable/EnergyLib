# SPDX-License-Identifier: 0BSD
# Run from repo root with scipy installed. Dispatch variables are explicit.
import subprocess
import json,numpy as np
from scipy.optimize import linprog
N=0
for line in subprocess.check_output(['node','tests/expansion.test.js','--data'], text=True).splitlines():
 if not line.startswith('['):continue
 cfg,t,bill=json.loads(line)
 paths=cfg['paths']
 n=4+4*sum(map(len,paths))
 T,L,P,E,*op=np.eye(n)
 cost=np.array(cfg['cost'])@np.stack([L,P,E])
 A=[cost,T];b=[cfg['budget'],1];eq=[]
 ops=iter(op)
 for path in paths:
  prev=0
  for h,d,g,a,r in path:
   u,c,y,x=[next(ops) for _ in range(4)]
   A.extend([u,u-L*a/100,c-P,y-P,x-E,T*d+c-u-y])
   b.extend([g,0,0,0,0,0])
   eq.append(x-prev*r/100-c*h*cfg['charge']/100+y*h*100/cfg['discharge'])
   prev=x
 z=linprog(-T,A,b,eq,np.zeros(len(eq)),method='highs')
 assert z.success and abs(z.x[0]-t)<1e-6
 w=linprog(cost,A,b,eq+[T],[0]*len(eq)+[z.x[0]],method='highs')
 assert w.success and abs(w.fun-bill)<1e-5,(N,bill,w.fun)
 N+=1
assert N==300
print(N,'explicit schedules matched service and least bill')
