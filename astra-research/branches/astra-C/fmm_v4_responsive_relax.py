"""Exact response-event relaxation for V4, min 7 projected terms in grade zero.
For each grade, use ranks of the two vector-side subsets of Strassen factors.
Then find minimal cover cost by off-zero points/edges; unused edge slots do not save.
"""
from functools import lru_cache
from itertools import product,combinations
import sympy as sp
from fmm_walsh_witness import D
from collections import Counter
import json
from pathlib import Path
V=(2,1,3)
g=lambda u: tuple((u[f]*V[f])^(u[(f+1)%3]*V[(f+1)%3]) for f in range(3))
response=[]
sides=[]
for a in (1,2,3):
    j=V.index(a)
    k=j; l=(j-1)%3
    # In the zero equations, grade-0 side k controls the vector on l, and vice versa.
    h=g(tuple(int(f==j) for f in range(3)))
    z1=tuple(0 if f==k else a for f in range(3))
    z2=tuple(0 if f==l else a for f in range(3))
    c=g(tuple(int(f!=j) for f in range(3)))
    response.extend((h,z1,z2,c))
    sides.append((k,l))
assert len(set(response))==12
E=[]
for ell in (1,2,3):
    for p,q in ((0,1),(1,0),(1,1)):
        S={(i,j,i^j) for i,j in product(range(4),repeat=2)
           if ((i&ell).bit_count()%2,(j&ell).bit_count()%2)==(p,q)}
        T=tuple(i for i,t in enumerate(response) if t in S)
        assert len(T)==3
        E.append(T)
# Off-zero edge with coset 0 missing at least one grade-zero factor: at most 2 responsive.
@lru_cache(None)
def savings(R):
    ans=0
    for A in E:
        if all(R[i] for i in A):
            N=list(R)
            for i in A:N[i]-=1
            ans=max(ans,1+savings(tuple(N)))
    return ans
ranks={}
for k in range(8):
    for C in combinations(range(7),k):
        ranks[C]=tuple(sp.Matrix([D[i][f] for i in C]).rank() if C else 0 for f in range(3))
@lru_cache(None)
def options(S,a):
    r=len(S); f,g0=sides[a];rks={k:set() for k in range(r+1)}
    for k in rks:
        for C in combinations(S,k):
            rks[k].add((ranks[C][f],ranks[C][g0]))
    out=[]
    X=range(5),range(3),range(3),range(3)
    for t in sorted(product(*X),key=sum):
        h,z1,z2,c=t
        if any(all(m<=n for m,n in zip(T,t)) for T in out):continue
        if r+h<4:continue
        if any(h+r-k+min(k,min(2,z1+k-a1)*min(2,z2+k-a2))>=4
               for k in range(max(0,2-c),r+1) for a1,a2 in rks[k]):
            out.append(t)
    return tuple(out)
@lru_cache(None)
def best_for(Ss):
    ans=20;sol=None
    for a,b,c in product(*(options(s,j) for j,s in enumerate(Ss))):
        R=a+b+c
        if sum(R)>ans*1.5:continue
        e=sum(R)-savings(R)
        if e<ans:ans=e;sol=R
    return ans,sol
def enum(u):
    Q={};counts=Counter()
    for F0 in combinations(range(7),u):
        leftover=tuple(i for i in range(7) if i not in F0)
        for tag in product((-1,0,1,2),repeat=len(leftover)):
            ell=len(tag)-tag.count(-1); L=15-3*u-ell
            if L<0:continue
            S=tuple(tuple(sorted(F0+tuple(i for i,t in zip(leftover,tag) if t==a))) for a in range(3))
            val,R=best_for(S)
            K=(ell,tuple(sorted(Counter(t for t in tag if t>=0).values())))
            z=Q.get(K,dict(minimum_cost=999,budget=L,alive=0))
            if val<z['minimum_cost']:z.update(minimum_cost=val,example=[F0,tag,R])
            z['alive']+=int(val<=L)
            Q[K]=z;counts[K]+=1
    return [(list(k),counts[k],v) for k,v in sorted(Q.items())]
if __name__=="__main__":
    O={u:enum(u) for u in (2,3,4,5)}
    print(json.dumps(O,indent=2))
    Path('C-FMM-53-v4-exact7-responsive-relax-result.json').write_text(json.dumps(O,indent=2))
