#!/usr/bin/env python3
"""Independent odd-label residue and ordered packet replay over F3(z)."""
from itertools import product,combinations
from random import Random
from collections import Counter
import json
from pathlib import Path
rt=Path(__file__).parent
rng=Random(550630)
p=3
def trim(a):
    a=list(a)
    for i in range(len(a)):a[i]%=3
    while a and not a[-1]:a.pop()
    return tuple(a)
def add(a,b):
    return trim([(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))])
def sc(c,a):return trim(c*x for x in a)
def sub(a,b):return add(a,sc(-1,b))
def mul(a,b):
    if not a or not b:return ()
    out=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        if x:
            for j,y in enumerate(b):out[i+j]+=x*y
    return trim(out)
def div(a,b):
    assert b
    a=trim(a)
    r=()
    while len(a)>=len(b):
        t=(0,)*(len(a)-len(b))+(a[-1]*b[-1]%3,)
        a=sub(a,mul(t,b))
        r=add(r,t)
    return r,a
def gcd(a,b):
    while b:a,b=b,div(a,b)[1]
    return sc(a[-1],a)
def lcm(a,b):
    q,r=div(a,gcd(a,b));assert not r
    return mul(q,sc(b[-1],b))
def poly(n,m):
    return trim((n//(3**i))%3 for i in range(m))
F=(2,1,0,0,1)
E=[poly(a,4) for a in range(81)]
T=[(a,b) for a,b in product(range(3),repeat=2)]
def mmf(a,b):return div(mul(a,b),F)[1]
def proj(a):
    a=a+(0,)*(3-len(a)) if len(a)<3 else a
    return (a[0],(a[1]+a[2])%3)
I={a:next(b for b in E if mmf(a,b)==(1,)) for a in E[1:]}
R={}
degen=0
for a in E[1:]:
    b=I[a]
    if len(mmf(a,a))<=1 and mmf(a,a)!=(1,):
        degen+=1
        assert sc(2,a)==b and all(x==0 for x in proj(a)) if proj(a)==proj(b) else True
    if proj(a)==proj(b):R.setdefault(proj(a),(a,b))
assert len(R)==9 and degen>0
U=(1,)
for s,r in R.values():U=lcm(U,s)
invU=I[div(U,F)[1]]
Adeg=7;Xdeg=len(U)-1+4;Cdeg=Adeg+Xdeg
def pA(a):return proj(div(a,F)[1])
def pX(x):return proj(mmf(div(x,F)[1],invU))
S={}
for t in T:
    prescribed=((-t[0])%3,(-2*t[1])%3)
    s,ri=R[prescribed]
    r,z=div(U,s);assert not z and mmf(div(r,F)[1],invU)==ri
    assert mul(s,r)==U and pA(s)==pX(r)==prescribed
    S[t]=(s,r)
def rnd(dim):return trim(rng.randrange(3) for _ in range(dim+1))
def vecsub(a,b): return tuple((x-y)%3 for x,y in zip(a,b))
def vecadd(a,b): return tuple((x+y)%3 for x,y in zip(a,b))
V=[add((u,),sc(v,F)) for u,v in T]
# Binary C892 is not used as a special-case law here: these are affine
# evaluations over F3, w=4 distinct lane slots (three shared slopes).
k=9;w=4
def lane(i,l):
    u,v=T[i];return (u+l*v)%3
def loc(i):
    priA=[(i,w-1,1)];priB=[(i,w-1,-1)]
    groups=[[(j,l,1) for j in range(k) if lane(i,l)==lane(j,l)] for l in range(w-1)]
    for l,G in enumerate(groups):
        for j,_,_ in G:
            if j!=i:
                priA.append((j,l,1));priB.append((j,l,1))
    e=Counter()
    for G in groups:
        for (u,l,a),(z,r,b) in product(G,repeat=2):e[u,z,l,r]+=a*b
    for (u,l,a),(z,r,b) in product(priA,priB):e[u,z,l,r]-=a*b
    for l in range(w):e[i,i,l,l]-=1
    assert all(not c or u!=z for (u,z,l,r),c in e.items())
    return priA,priB,groups,[(u,z,l,r,c) for (u,z,l,r),c in e.items() if c]
Err=list(map(loc,range(k)))
ring=10
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%ring for i in range(2) for j in range(2))
def rs(c,X):return tuple(c*v%ring for v in X)
def agg(X):
    a=[0]*4
    for x in X:a=[(u+v)%ring for u,v in zip(a,x)]
    return tuple(a)
def mat():return tuple(rng.randrange(ring) for _ in range(4))
stats=Counter()
for t in T:
    s,r=S[t]
    for _ in range(30):
        xc=rnd(Xdeg);bc=rnd(Cdeg)
        while True:
            ac=rnd(Adeg)
            if vecsub(pX(xc),pA(ac))==t:break
        av=[add(ac,mul(s,v)) for v in V]
        xv=[add(xc,mul(r,v)) for v in V] # X numerator over U
        bv=[add(sub(bc,mul(mul(s,v),xc)),mul(U,mul(v,v))) for v in V] # h(v)=v^2
        yv=[add(b,mul(a,x)) for a,x,b in zip(av,xv,bv)]
        assert len(set(av))==len(set(xv))==k
        assert max(map(len,av))<=Adeg+1 and max(map(len,xv))<=Xdeg+1
        assert len(set(pA(a) for a in av))>1 or t==(0,0)
        assert all(vecsub(pX(x),pA(a))==t and len(y)<=Cdeg+1 for a,x,y in zip(av,xv,yv))
        left=[[mat() for _ in range(w)] for j in range(k)]
        right=[[mat() for _ in range(w)] for j in range(k)]
        bank={}
        for i in range(k):
            AA,BB,Gs,Ei=Err[i]
            own=mm(agg(rs(c,left[u][l]) for u,l,c in AA),agg(rs(c,right[u][l]) for u,l,c in BB))
            terms=[rs(-1,own)];bad=list(terms)
            for G in Gs:
                v=mm(agg(rs(c,left[u][l]) for u,l,c in G),agg(rs(c,right[u][l]) for u,l,c in G))
                terms.append(v);bad.append(v)
            for u,z,l,q,c in Ei:
                sig=vecsub(pX(xv[z]),pA(av[u]))
                delta=sub(V[z],V[u])
                role=div(delta,F)[1]
                bit=role[0] if role else 0
                assert len(role)<=1
                if bit:assert sig[bit-1]==0
                e=sub(sub(yv[z],mul(av[u],xv[z])),bv[u])
                assert e==sc(2,mul(U,mul(delta,delta))) # 1/2 = 2
                key=(av[u],bv[u],xv[z],yv[z],l,q)
                if key not in bank:bank[key]=mm(left[u][l],right[z][q])
                terms.append(rs(-c,bank[key]))
                bad.append(rs(-c,mm(right[z][q],left[u][l])))
                stats["ordered_bank_occurrences"]+=1
                if bit:stats["nonzero_symbol_forced_zero"]+=1
            want=agg(mm(left[i][l],right[i][l]) for l in range(w))
            assert agg(terms)==want
            stats["wrong_order_failures"]+=(agg(bad)!=want)
            stats["ordered_outputs"]+=1
        stats["packets"]+=1
# Exact small expanded check of the full-alphabet Sauer counting rule.
q=3;n=2
cube=list(product(range(q),repeat=n))
for mask in range(1<<len(cube)):
    Y={v for i,v in enumerate(cube) if mask>>i&1}
    dim=max((s for s in range(n+1) if any(len({tuple(x[i] for i in J) for x in Y})==q**s
             for J in combinations(range(n),s))),default=-1)
    rhs=sum((q-1)**(n-s)*len(list(combinations(range(n),s))) for s in range(dim+1))
    assert len(Y)<=rhs
out=dict(label_prime=3,role_degree=4,all_types=len(R),symbolic_function_local_dims=[Adeg+1,Xdeg+1,Cdeg+1],
         data_ring_matrix_modulus=ring,checked_nonunit_direction_relations=degen,sauer_families=512,**stats)
(rt/"RR-SUNIT-PALETTE-STRICT-LINEAR-ODD-PRIME-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(out)
