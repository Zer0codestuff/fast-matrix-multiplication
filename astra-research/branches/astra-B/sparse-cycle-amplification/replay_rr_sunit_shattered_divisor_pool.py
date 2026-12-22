#!/usr/bin/env python3
"""Actual divisor-subset inverse population, independent projections and shattering in F2(z)."""
from itertools import combinations,product
from random import Random
from collections import Counter
import json
from pathlib import Path
rt=Path(__file__).parent
rng=Random(55063019)
def mul(a,b):
    v=0
    while b:
        if b&1:v^=a
        a<<=1;b>>=1
    return v
def div(a,b):
    c=0
    while a and a.bit_length()>=b.bit_length():
        h=a.bit_length()-b.bit_length()
        c^=1<<h;a^=b<<h
    return c,a
def mod(a,b):return div(a,b)[1]
def prod(L):
    r=1
    for v in L:r=mul(r,v)
    return r
def inv(a,b):
    assert a
    return next(u for u in range(1,1<<(b.bit_length()-1)) if mod(mul(a,u),b)==1)
def irreducibles(k):
    return [q for q in range((1<<k)+1,1<<(k+1),2)
            if all(mod(q,z) for j in range(1,k//2+1) for z in range(1<<j,1<<(j+1)))]
pool=irreducibles(7)[:16]
roles0=irreducibles(8)
assert len(pool)==16 and len(roles0)==30
U=prod(pool)
D0=prod(pool[:8])
words=list(combinations(range(16),8))
# Every degree-56 divisor makes a principal ratio on the rational field.
# One zero/pole at infinity has cancelled because both subset sizes are 8.
role_to_values={}
for R in roles0:
    P=[mod(z,R) for z in pool]
    assert all(P)
    id0=inv(mod(D0,R),R)
    vals=[mod(mul(prod(P[j] for j in u),id0),R) for u in words]
    ins=[0]+[inv(a,R) for a in range(1,256)]
    role_to_values[R]=(vals,[ins[v] for v in vals])
attempts=[]
for rep in range(40):
    roles=rng.sample(roles0,7)
    pA=[rng.randrange(1,256) for _ in roles]
    pX=[rng.randrange(1,256) for _ in roles]
    vals={}
    tests=[]
    for R,a,b in zip(roles,pA,pX):
        ss,rr=role_to_values[R]
        tests.append(([(a&s).bit_count()%2 for s in ss],[(b&r).bit_count()%2 for r in rr]))
    for k,W in enumerate(words):
        t=0
        for j,(A,B) in enumerate(tests):
            if A[k]!=B[k]:break
            t|=A[k]<<j
        else:vals.setdefault(t,W)
    winner=None
    for d in range(7,3,-1):
        for J in combinations(range(7),d):
            projected={sum(((t>>v)&1)<<i for i,v in enumerate(J)):u for t,u in vals.items()}
            if len(projected)==1<<d:
                winner=(J,projected);break
        if winner:break
    attempts.append(len(vals))
    if winner:break
assert winner is not None
J,chooser=winner
roles=[roles[i] for i in J]
pA=[pA[i] for i in J]
pX=[pX[i] for i in J]
n=len(J)
d=4;k=16;w=4
modroles=prod(roles)
B=[mul(div(modroles,R)[0],inv(mod(div(modroles,R)[0],R),R)) for R in roles]
V=[0]*k
stats=Counter()
factors={}
for u in range(k):
    for i in range(d):
        if (u>>i)&1:V[u]^=B[i]
    for i,R in enumerate(roles):
        assert mod(V[u],R)==((u>>i)&1)
def projections(a,x):
    za=0;zx=0
    for i,R in enumerate(roles):
        aa=mod(mul(mod(a,R),invD[i]),R)
        xx=mod(mul(mod(x,R),invU[i]),R)
        za|=((pA[i]&aa).bit_count()%2)<<i
        zx|=((pX[i]&xx).bit_count()%2)<<i
    return za,zx
invD=[inv(mod(D0,R),R) for R in roles]
invU=[inv(mod(U,R),R) for R in roles]
for t,W in chooser.items():
    sn=prod(pool[i] for i in W)
    rn=mul(D0,div(U,sn)[0])
    assert mul(sn,rn)==mul(D0,U)
    assert projections(sn,rn)==(t,t)
    factors[t]=(sn,rn)
H=[0]*k
for u in range(k):
    for i,j in combinations(range(d),2):
        if (u>>i)&1 and (u>>j)&1:H[u]^=mul(B[i],B[j])
F4=[[mod(mul(a,b),0b111) for b in range(4)] for a in range(4)]
def lane(i,l):return (i&3)^F4[l][i>>2]
def local(i):
    pa=[(i,w-1,1)];pb=[(i,w-1,-1)]
    groups=[[(j,l,1) for j in range(k) if lane(i,l)==lane(j,l)] for l in range(w-1)]
    for l,G in enumerate(groups):
        for j,_,_ in G:
            if j!=i:
                pa.append((j,l,1));pb.append((j,l,1))
    e=Counter()
    for G in groups:
        for (u,l,a),(z,r,b) in product(G,repeat=2):e[u,z,l,r]+=a*b
    for (u,l,a),(z,r,b) in product(pa,pb):e[u,z,l,r]-=a*b
    for l in range(w):e[i,i,l,l]-=1
    assert all(not c or u!=z for (u,z,l,r),c in e.items())
    return pa,pb,groups,[(u,z,l,r,c) for (u,z,l,r),c in e.items() if c]
Err=list(map(local,range(k)))
ring=15
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%ring for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%ring for v in X)
def agg(X):
    a=[0]*4
    for x in X:a=[(u+v)%ring for u,v in zip(a,x)]
    return tuple(a)
def mat():return tuple(rng.randrange(ring) for _ in range(4))
DI=mul(D0,U)
DA=D0.bit_length()-1+8*n
DX=U.bit_length()-1+8*n
DC=DA+DX
pad=lambda d:rng.getrandbits(d+1)
for t,(sn,rn) in factors.items():
    for _ in range(2):
        xc=pad(DX);bc=pad(DC)
        while True:
            ac=pad(DA)
            at,xt=projections(ac,xc)
            if at^xt==t:break
        av=[ac^mul(sn,v) for v in V]
        xv=[xc^mul(rn,v) for v in V]
        bv=[bc^mul(mul(sn,v),xc)^mul(DI,h) for v,h in zip(V,H)]
        yv=[b^mul(a,x) for a,x,b in zip(av,xv,bv)]
        assert all(a^b==t for a,b in map(projections,av,xv))
        assert len(set(av))==len(set(xv))==k
        left=[[mat() for _ in range(w)] for j in range(k)]
        right=[[mat() for _ in range(w)] for j in range(k)]
        bank={}
        for i in range(k):
            AA,BB,Gs,Ei=Err[i]
            own=mm(agg(sc(c,left[u][l]) for u,l,c in AA),agg(sc(c,right[u][l]) for u,l,c in BB))
            terms=[sc(-1,own)];bad=list(terms)
            for G in Gs:
                v=mm(agg(sc(c,left[u][l]) for u,l,c in G),agg(sc(c,right[u][l]) for u,l,c in G))
                terms.append(v);bad.append(v)
            for u,z,l,q,c in Ei:
                au,xz=projections(av[u],xv[z])
                sigma=au^xz; delta=u^z; v=V[delta]
                assert sigma==t^(t&delta)
                e=yv[z]^mul(av[u],xv[z])^bv[u]
                assert e==mul(DI,mul(v,V[z])^H[z]^H[u])
                key=(av[u],bv[u],xv[z],yv[z],l,q)
                if key not in bank:bank[key]=mm(left[u][l],right[z][q])
                terms.append(sc(-c,bank[key]))
                bad.append(sc(-c,mm(right[z][q],left[u][l])))
                stats["ordered_bank_occurrences"]+=1
            want=agg(mm(left[i][l],right[i][l]) for l in range(w))
            assert agg(terms)==want
            stats["wrong_order_failures"]+=(agg(bad)!=want)
            stats["ordered_outputs"]+=1
        stats["packets"]+=1
out=dict(pool_size=len(pool),principal_subset_units=len(words),fresh_role_options=len(roles0),
         sampled_roles=7,realized_counts_until_first_success=attempts,shattered_roles=n,
         shattered_types=len(factors),local_numerator_degree_bounds=[DA,DX,DC],label_base=2,k=k,w=w,
         data_ring_matrix_modulus=ring,**stats)
(rt/"RR-SUNIT-PALETTE-DIVISOR-SHATTER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(out)
