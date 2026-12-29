# SPDX-License-Identifier: 0BSD
"""Independent HiGHS optimization using physical per-minute flows."""
import numpy as np, subprocess, json
from scipy.optimize import linprog
rng=np.random.default_rng(82)
cases=[]
for _ in range(80):
    N=int(rng.integers(2,15))
    B,Q=[[10,6],[20,4],[25,0],[20,9],[15,3]][int(rng.integers(5))]
    cases.append([B,Q,12,8,int(rng.integers(9)),100,500,int(rng.integers(20)),N,min(4,N-1),2,3])
src="""const f=require('./tests/timing.test.js')
console.log(JSON.stringify(JSON.parse(require('fs').readFileSync(0)).map(a=>f(a)),(_,v)=>typeof v==='bigint'?String(v):v))"""
data=json.loads(subprocess.check_output(['node','-e',src],input=json.dumps(cases).encode()))
count=0
for a,z in zip(cases,data):
    B,Q,S,D,H,P,V,T,N,M,R,G=a
    values=[P*(2*D-H)]
    for n in range(1,N+1,2):
        j=np.arange(n+1)
        vote=linprog(-1.*(j>n/2),A_eq=[j**0,j,j*(j-1)],b_eq=[1,n*B/100,n*(n-1)*Q/100])
        if not vote.success:
            assert vote.status==2 and n in z['skipped']
            continue
        for l in range(min(M,N-n)+1):
            s=(S+(R-S)*l/M)/100
            e=s-(1-2*s)*vote.fun
            # x,y, four gaps WW,EE,WE,EW, common West, W conditional, E conditional
            d=n+l
            c=[P,P]+[(1-e)*V/2]*2+[e*V/2]*2+[0]*(2*N-d)
            mat=np.zeros((4,len(c)))
            mat[:,2:6]=-np.eye(4)
            mat[[0,2],0]=-1
            mat[[1,3],1]=-1
            mat[:,6:6+d]=np.array([-1,1,-1,1])[:,None]
            mat[0,6+d:6+N]=-1
            mat[3,6+d:6+N]=1
            mat[1,6+N:]=1
            mat[2,6+N:]=-1
            lp=linprog(c,A_ub=mat,b_ub=[-D,H-D,-D,H-D],bounds=[(0,None)]*6+[(0,H/N)]*(2*N-d))
            assert lp.success
            row=next(r for r in z['rows'] if r['n']==n and r['listen']==l)
            values.append(lp.fun+l*G+n*T)
            assert abs(row['vote']+vote.fun)<1e-8 and abs(values[-1]-row['cost'])<1e-7
            count+=1
    assert abs(min(values)-z['best']['cost'])<1e-7
print(count,'independent dispatch LP checks passed across',len(cases),'menus')
