#!/usr/bin/env python3
"""Independent linear-group orbit bounds and exact native F3 size-two formula."""
import argparse,json
from functools import lru_cache
from itertools import product,combinations_with_replacement
from math import prod
from transvection_test import F
@lru_cache(None)
def gaussian(q,n,k):
    if k<0 or k>n:return 0
    if k in (0,n):return 1
    return gaussian(q,n-1,k)+q**(n-k)*gaussian(q,n-1,k-1)
def pg(q,n):
    if n==0:return 1
    return prod(q**n-q**i for i in range(n))//(q-1)
def mcount(q,n,r):return gaussian(q,n,r)**2*pg(q,r)
def N(q,n,a,b,t):
    d=n-b-t
    return gaussian(q,n,a)*gaussian(q,a,t)*gaussian(q,n-a,d)*q**((a-t)*d)
def tvals(n,a,b):return range(max(0,a-b),min(a,n-b)+1)
def orbit_floor(q,n,ranks):
    L=(q**n-1)*(q**(n-1)-1)//(q-1)**2
    if ranks==(1,1,1):return L**3
    P=[(ranks[i-1],ranks[i]) for i in range(3)]
    ans=None
    for ts in product(*(tvals(n,a,b) for a,b in P)):
        flags=[N(q,n,a,b,t)*pg(q,t) for (a,b),t in zip(P,ts)]
        low=max(prod(flags),*(flags[i]*mcount(q,n,ranks[(i+1)%3]) for i in range(3)))
        if ranks[-1]==n:
            if ranks[-2]>1:low=max(low,mcount(q,n,n)*mcount(q,n,ranks[-2]))
            else:low=max(low,mcount(q,n,n)*L**2)
        ans=low if ans is None else min(low,ans)
    return ans
def flags_table(n):
    rows=[]
    for a,b,c in combinations_with_replacement(range(1,4),3):
        if c==1:continue
        def ex(a,b):
            t=min(a,n-b)
            return (a+b)*n-a*a-b*b+min(0,t*(a-b-t))
        rows.append((a,b,c,ex(a,b)+ex(b,c)+ex(c,a)))
    return dict(n=n,rows=rows)
def audit_counts():
    cases=[]
    for q,n in [(3,3),(4,4),(5,5),(3,6),(4,6),(7,7),(8,8),(9,9),(3,9),(5,10),(11,11)]:
        L=(q**n-1)*(q**(n-1)-1)//(q-1)**2
        R=list(combinations_with_replacement(range(1,n+1),3))
        bad=[r for r in R if orbit_floor(q,n,r)<L**3]
        assert not bad,(q,n,bad)
        cases.append(dict(q=q,n=n,triples=len(R),bound=L**3))
    return dict(tables=[flags_table(i) for i in (4,5,6)],defining_cases=cases)
I=(1,0,0,1)
def scal(F,M,a):return tuple(F.m(x,a) for x in M)
def mm(F,A,B):
    return tuple(F.s(F.m(A[2*i],B[j]),F.m(A[2*i+1],B[2+j])) for i,j in product(range(2),repeat=2))
def adj(F,A):return (A[3],F.N[A[1]],F.N[A[2]],A[0])
def det(F,A):return F.s(F.m(A[0],A[3]),F.N[F.m(A[1],A[2])])
def inv(F,A):return scal(F,adj(F,A),F.inv(det(F,A)))
def prim(F,A):
    a=next(x for x in A if x);return scal(F,A,F.inv(a))
def trans(A):return (A[0],A[2],A[1],A[3])
def calc_symbolic(q=3):
    assert q==3
    F0=F(q)
    X=sorted({prim(F0,t) for t in product(range(q),repeat=4) if det(F0,t)})
    assert len(X)==q*(q*q-1)
    def dot(A,B):
        a,b,c,d=mm(F0,A,adj(F0,B));return F0.s(a,d)
    bases=(I,(1,0,0,2),(0,1,1,0),(0,1,2,0))
    assert all(det(F0,U) and not dot(U,V) for U,V in combinations(bases))
    wt={U:2 if U in bases else 1 for U in X}
    frac={U:F0.m(wt[U],F0.inv(dot(U,U))) for U in X}
    for l in range(4):
        B=tuple(int(j==l) for j in range(4))
        assert tuple(F0.s(*(F0.m(frac[U],dot(U,B),U[i]) for U in X)) for i in range(4))==B
    pts=[(U,V,mm(F0,adj(F0,U),adj(F0,V)),F0.m(frac[U],frac[V])) for U,V in product(X,repeat=2)]
    forms=[(trans(U),trans(V),trans(W),a) for U,V,W,a in pts]
    cert=0
    for a,b,c in product(range(4),repeat=3):
        i,j=divmod(a,2);k,l=divmod(b,2);m,n=divmod(c,2)
        assert F0.s(*(F0.m(U[a],V[b],W[c],z) for U,V,W,z in forms))==int(j==k and l==m and n==i)
        cert+=1
    S={(prim(F0,U),prim(F0,V),prim(F0,W)) for U,V,W,a in pts};assert len(S)==576
    actions=0
    for i in range(3):
        for G in ((1,1,0,1),(1,0,1,1),(2,0,0,1)):
            gs=[I,I,I];gs[i]=G;gi=list(map(lambda x:inv(F0,x),gs))
            B=set()
            for U,V,W in S:
                P=[]
                for j,Xj in enumerate((U,V,W)):
                    P.append(prim(F0,mm(F0,mm(F0,gs[(j+1)%3],Xj),gi[j])))
                B.add(tuple(P))
            assert B==S;actions+=1
    m=dict(q=q,n=2,products=len(pts),equations=cert,independent_generator_checks=actions,
           edgewise_product_count=(q*(q+1))**3)
    return m,forms
def combinations(seq):
    return ((seq[i],seq[j]) for i in range(len(seq)) for j in range(i))
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--factors',action='store_true');opt=P.parse_args()
    m,z=calc_symbolic()
    print(json.dumps(dict(metadata=m,factors=z) if opt.factors else dict(counts=audit_counts(),explicit=m),indent=2))
