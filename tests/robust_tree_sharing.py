"""Finite exact controls for the robust tree and shock filter."""
from itertools import product
cases=cuts=filter_checks=gaps=0
for n in range(2,5):
    F=[(1<<(i+1))-1 for i in range(n-1)]
    E=[(i,i+1) for i in range(n-1)]
    def split(g,A): return bool(g&A) and bool(g&~A)
    def cross(e,A): return bool((A>>e[0]&1)^(A>>e[1]&1))
    for g,h,b,c,k in product(range(1<<n),range(1<<n),range(3),range(3),range(3)):
        S=[g,h]; d=[b,c]
        D=[m for m in range(4) if m.bit_count()<=k]
        def demand(m,A):
            return sum(d[i] for i in range(2) if (m>>i&1) and split(S[i],A))
        vals=[[demand(m,A) for A in F] for m in D]
        C=[max(v[i] for v in vals) for i in range(len(F))]
        cases+=1
        if sum(C)<max(map(sum,vals)): raise ValueError("gap")
        if sum(C)>max(map(sum,vals)): gaps+=1
        for m in D:
            for A in range(1<<n):
                if sum(C[i] for i,e in enumerate(E) if cross(e,A))<demand(m,A):
                    raise ValueError("robust feasibility")
                cuts+=1
                filt=m & sum(1<<i for i,g in enumerate(S) if split(g,A))
                if filt not in D or demand(filt,A)!=demand(m,A):
                    raise ValueError("shock filtering")
                filter_checks+=1
if (cases,cuts,filter_checks,gaps)!=(9072,336384,336384,176):
    raise ValueError("coverage")
# Explicit path 0–1–2 with two adjacent shared objects, k=1.
fundamental=(1,3)
groups=(3,6)
rows=[tuple(int(split(g,A)) for A in fundamental) for g in groups]
if rows!=[(1,0),(0,1)] or sum(max(v[i] for v in rows) for i in (0,1))!=2:
    raise ValueError("strict gap")
if max(map(sum,rows))!=1: raise ValueError("adaptive")
print(cases,cuts,filter_checks,gaps)
