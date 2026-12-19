"""Sparse Pfaffian plus exact factorability equations, with bounded modular XL diagnostic."""
from pathlib import Path
from itertools import product, permutations, combinations_with_replacement
from collections import Counter
import argparse,json
from sympy import sympify,Poly,QQ
from flint import fmpz_mpoly_ctx
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--degree',type=int,default=4);P.add_argument('--pfaffian-limit',type=int,default=500)
a=P.parse_args();p=a.prime
J=json.loads(Path('C-FMM-193-full-tetrahedral-adapted-Pfaffians.json').read_text())
N=tuple(J['names']);n=len(N)
C=fmpz_mpoly_ctx.get(N+('X','Y','Z'))
V=C.gens();XYZ=V[n:];M=list(combinations_with_replacement(range(3),3))
def mon(v):
    x=XYZ[0]**0
    for j in v:x*=XYZ[j]
    return x
seed=[]
for k in range(4):
    F=3*mon((0,1,2))
    for j,t in enumerate(M):F-=len(set(permutations(t)))*V[10*k+j]*mon(t)
    H=[[F.derivative(n+i).derivative(n+j) for j in range(3)] for i in range(3)]
    D=sum(((-1)**sum(q[i]>q[j] for i in range(3) for j in range(i+1,3))*H[0][q[0]]*H[1][q[1]]*H[2][q[2]]
       for q in permutations(range(3))),0)-18*F
    O={}
    for m,c in D.to_dict().items():O.setdefault(m[n:],{})[m[:n]]=int(c)
    assert len(O)==10
    seed.extend(O.values())
X=tuple(map(sympify,N))
for R in sorted(J['equations'],key=lambda R:(R['monomials'],R['degree']))[:a.pfaffian_limit]:
    Q=Poly(sympify(R['poly']),*X,domain=QQ).primitive()[1]
    seed.append({tuple(m):int(c) for m,c in Q.terms()})
def base(m):
    return sum(int(x)<<(3*(n-i-1)) for i,x in enumerate(m))+ (sum(m)<<(3*n))
def monomial_degree(k):return k>>(3*n)
P0=[];seen=set()
for qq in seed:
    r={(base(m)):c%p for m,c in qq.items() if c%p}
    if not r:continue
    k=max(r);s=pow(r[k],-1,p);r={m:v*s%p for m,v in r.items()}
    w=tuple(sorted(r.items()))
    if w not in seen:P0.append(r);seen.add(w)
P0.sort(key=lambda r:(monomial_degree(max(r)),len(r)))
def reducer(r,Q):
    r=r.copy();R={}
    while r:
        m=max(r)
        if m not in Q:R[m]=r.pop(m);continue
        c=r[m]
        for j,q in Q[m].items():
            w=(r.get(j,0)-c*q)%p
            if w:r[j]=w
            elif j in r:del r[j]
    return R
var=[base(tuple(int(j==i) for j in range(n))) for i in range(n)]
Q={};halt=False;processed=0
for oo in P0:
    d0=monomial_degree(max(oo));q=a.degree-d0
    if q<0:continue
    for deg in range(q+1):
      for t in combinations_with_replacement(range(n),deg):
        w=sum(var[i] for i in t)
        r=reducer({f+w:c for f,c in oo.items()},Q);processed+=1
        if not r:continue
        k=max(r)
        z=pow(r[k],-1,p)
        Q[k]={f:c*z%p for f,c in r.items()}
        if k==0:halt=True;break
      if halt:break
    if halt:break
    if processed%100==0:print('processed',processed,'pivots',len(Q),flush=True)
d=Counter(monomial_degree(k) for k in Q)
out=dict(prime=p,max_degree=a.degree,generators=len(P0),processed=processed,rank=len(Q),
         ranks_per_pivot_degree={int(k):int(v) for k,v in d.items()},modular_unit=halt)
Path(a.out).write_text(json.dumps(out,indent=2));print(out,flush=True)
