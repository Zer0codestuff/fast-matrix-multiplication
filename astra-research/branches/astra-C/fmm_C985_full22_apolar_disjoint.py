#!/usr/bin/env python3
"""Pair compatibility with F747/C983 disjoint two-width supports at t=6."""
from contextlib import redirect_stdout
from io import StringIO
with redirect_stdout(StringIO()):
 import fmm_C984_full22_apolar_pair as S
from itertools import product,combinations

I=list(product(range(2),repeat=4)) # u,v,j,k
J={v:i for i,v in enumerate(I)}
def allowed(AB,AC):
    p=list(range(17))
    def find(i):
        while p[i]!=i:i=p[i]
        return i
    def add(i,j):
        i=find(i);j=find(j)
        if i!=j:p[i]=j
    for u,v,j,k in I:
        n=J[u,v,j,k]
        if v!=j and not (AB[u]&(1 if v<j else 4)):add(n,16)
        if u!=k and not (AC[v]&(1 if u<k else 4)):add(n,16)
        if v==j and not (AB[u]&2):add(n,J[u,1-v,1-j,k])
        if u==k and not (AC[v]&2):add(n,J[1-u,v,j,1-k])
    p0=find(16)
    return [[I[i] for i in range(16) if find(i)==j] for j in sorted({find(i) for i in range(16)}-{p0})]

def test(p,t=6):
    ty=S.types(p)
    A={c:S.kernel([c],p,0) for c in ty}
    B={c:S.kernel([c],p,1) for c in ty}
    C={(c,d):S.kernel([c,d],p,1,True) for c in ty for d in ty}
    P=[]
    for T in S.partitions(t,p):
        if any(c!=(0,0) for c in T[2:]):continue
        a=sum(A[c] for c in T); b=sum(B[c] for c in T)+sum(C[c,d] for c,d in combinations(T,2))
        if min(a,b)>=3*t:P.append(T)
    hist={}
    low=10000; high=0
    survive=[]
    for AB,AC in product(P,repeat=2):
        N=[[len(allowed(AB[w],AC[t-1-z])) for z in range(t)]for w in range(t)]
        diag=sum(N[w][w] for w in range(t))
        allD=sum(map(sum,N))
        hist[(diag,allD)]=hist.get((diag,allD),0)+1
        low=min(low,allD);high=max(high,allD)
        if allD>=3*t:survive.append((AB,AC,N))
    print("p=%d survivors AB %d, pair %d, relative diag and total hist %s"%(p,len(P),len(survive),hist))
    for T in P:print("  P",T)
    return survive
if __name__=="__main__":
 for p in (2,3):test(p)
