#!/usr/bin/env python3
"""Borel root upper-relaxation of third (111) interface, width 6."""
from contextlib import redirect_stdout
from io import StringIO
from functools import lru_cache
from itertools import product
with redirect_stdout(StringIO()):
 import fmm_C985_full22_apolar_disjoint as D
S=D.S
t=6
roots=[(i,j) for i in range(t) for j in range(t) if i!=j]
R={e:k for k,e in enumerate(roots)}
def children(i,j):
    return [(u,j) for u in range(i) if u!=j]+[(i,v) for v in range(j+1,t) if v!=i]+([(j,i)] if i>j else [])
@lru_cache(None)
def closure(i,j):
    m=1<<R[i,j]
    for e in children(i,j):
        m|=closure(*e)
    return m
cl=[closure(*e) for e in roots]
upper={e:1<<R[e] for e in roots if e[0]<e[1]}
lower={e:1<<R[e] for e in roots if e[0]>e[1]}
@lru_cache(None)
def dg(m,p):
    missing=[(i,j) for (i,j),k in upper.items() if not m&k]
    allmin=[{i:1,j:-1} for (i,j),k in lower.items() if m&k]
    for v in allmin:
        if any((v.get(i,0)-v.get(j,0))%p for i,j in missing):return None
    rank=S.rank([dict(v) for v in allmin]+[{i:1 for i in range(t)}],p)-1
    return (rank,missing)
def possible_masks(p,maxbudget):
    S0={0}
    for c in cl:
        S0.update([b|c for b in S0 if (b|c).bit_count()<=maxbudget])
    return sorted([m for m in S0 if dg(m,p) is not None],key=lambda m:(m.bit_count(),m))
def census(p=2,cap=14):
    masks=possible_masks(p,cap)
    price={m:m.bit_count()+dg(m,p)[0] for m in masks}
    masks=[m for m in masks if price[m]<=cap]
    under={m:[n for n in masks if n&m==n] for m in masks}
    ans=[]
    for a in masks:
        for b in under[a]:
            if price[a]+price[b]>cap:continue
            for c in under[a]:
                k=price[a]+price[b]+price[c]
                if k>cap:continue
                for d in under[b&c]:
                    if k+price[d]<=cap:
                        ans.append((d,b,c,a))                         # slots high index high flag
    print("p=%d masks=%d feasible combinations=%d"%(p,len(masks),len(ans)))
    return ans

def form_candidate(AB,AC,rootsmask,p):
    ans=0
    for b,(w,z) in enumerate(roots):
        if not any((m>>b)&1 for m in rootsmask):continue
        for C in D.allowed(AB[w],AC[t-1-z]):
            if all((rootsmask[2*j+k]>>b)&1 for u,v,j,k in C):ans+=1
    cols=[]; blk=[]
    for w in range(t):
        for C in D.allowed(AB[w],AC[t-1-w]):
            cols.append(set(C));blk.append(w)
    # Coupling via diagonal BC space: any missing upper root forces
    # entries at its two width positions to be equal in that BC outer cell.
    Rows={}
    for i,(V,w) in enumerate(zip(cols,blk)):
        for u,v,j,k in V:
            for a,b in dg(rootsmask[j*2+k],p)[1]:
                if w not in (a,b):continue
                x=(u,v,j,k,a,b)
                Rows.setdefault(x,{})[i]=1 if w==a else -1
    return ans+len(cols)-S.rank(list(Rows.values()),p),ans
if __name__=="__main__":
 for p in (2,3,101):
    with redirect_stdout(StringIO()): pairs=D.test(p)
    rr=census(p); best=0; bx=None; hit=0
    for AB,AC,N in pairs:
       for M in rr:
          x,y=form_candidate(AB,AC,M,p)
          if x>best:best=x;bx=(AB,AC,[[(i,j) for r,(i,j) in enumerate(roots) if m>>r&1] for m in M],y)
          if x>=18:hit+=1
    print("p=%d complete relaxed best=%d passes=%d witness=%s"%(p,best,hit,bx))
