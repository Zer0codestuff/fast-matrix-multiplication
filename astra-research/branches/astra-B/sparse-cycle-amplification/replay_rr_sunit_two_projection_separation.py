#!/usr/bin/env python3
"""A non-subfield prime-degree realization of the S-unit tile and exact tape."""
from pathlib import Path
from itertools import product
from collections import Counter
import json, random
rt=Path(__file__).parent
def table(m,modpoly):
    Q=1<<m
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1;b>>=1
            if a&Q:a^=modpoly
        return r
    M=[[mul(a,b) for b in range(Q)] for a in range(Q)]
    for a in range(1,Q):assert len(set(M[a]))==Q
    return M
M=table(7,0b10000011) # z^7+z+1
J=table(2,0b111)
Q=128
def mul(a,b):return M[a][b]
Z=2
zi=M[Z].index(1)
def bar(p):
    x=0;q=1
    while p:
        if p&1:x^=q
        q=J[q][2];p>>=1
    return x
def trace(u):
    v=u^J[u][u];assert v in (0,1);return v
Ad=list(range(16));Xd=[mul(zi,x) for x in range(16)];Cd=[mul(zi,x) for x in range(128)]
# C=L(P_0+6P_inf) is the entire width-7 ambient field in this fixture.
zi_role=J[2].index(1)
pa=lambda a:bar(a)&1
px=lambda x:(lambda a: (a^(a>>1))&1)(J[zi_role][bar(mul(x,Z))])
assert len(set(Ad))==len(set(Xd))==16
assert all(mul(a,x) in Cd for a,x in product(Ad,Xd))
V=[0,1,7,6] # role residue [0,1,0,1]
d=2;w=3
S=[Z,1];R=[zi,1]
assert any(((a^(a>>1))&1)!=(a&1) for a in range(4))
assert all(mul(S[t],R[t])==1 for t in (0,1))
assert all(pa(mul(S[t],v))==px(mul(R[t],v))==t*(i&1) for t in (0,1) for i,v in enumerate(V))
h=lambda vi: 7 if vi==3 else 0
# C892's two coordinates over F2.
def lane(i,l):return (i>>l)&1
Acos=sorted({min(a^b for b in Ad) for a in range(Q)})
Xcos=sorted({min(x^b for b in Xd) for x in range(Q)})
assert len(Acos)==len(Xcos)==8
atr={a^a0:(a0,a) for a in Ad for a0 in Acos}
xtr={x^x0:(x0,x) for x in Xd for x0 in Xcos}
assert len(atr)==len(xtr)==Q
# Count exact coefficients and template corrections for each selected slot.
Err={}
for i in range(4):
    priA=[(i,2,1)];priB=[(i,2,-1)]
    groups=[[(j,l,1) for j in range(4) if lane(i,l)==lane(j,l)] for l in range(2)]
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
    Err[i]=(priA,priB,groups,[(u,z,l,r,c) for (u,z,l,r),c in e.items() if c])
rng=random.Random(9202335)
ring=15
def mm(A,B):return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%ring for i in range(2) for j in range(2))
def sc(c,X):return tuple(c*v%ring for v in X)
def agg(X):
    a=[0]*4
    for x in X:a=[(u+v)%ring for u,v in zip(a,x)]
    return tuple(a)
def mat():return tuple(rng.randrange(ring) for _ in range(4))
stats=Counter()
# Exact literal global-edge partition: every pair of local slope and abscissa
# maps to exactly one physical pair per coset, and intercepts are arbitrary
# because C is full. Check all edges by computing the actual physical y.
for a,x,b in product(range(Q),repeat=3):
    a0,al=atr[a];x0,xi=xtr[x]
    be=b^mul(al,x0)
    up=be^mul(al,xi)
    y=up^mul(a0,x0)^mul(a0,xi)
    assert y==b^mul(a,x)
    stats["physical_edges"]=stats["physical_edges"]+1
# Compile one entire local tile plus another physical representative.
for a0,x0 in ((0,0),(Acos[3],Xcos[5])):
    L={(a,b):[mat() for _ in range(w)] for a,b in product(Ad,Cd)}
    B={(x,y):[mat() for _ in range(w)] for x,y in product(Xd,Cd)}
    bank={}
    seen=set()
    for t in (0,1):
        cs=sorted({min(x^mul(R[t],v) for v in V) for x in Xd})
        for xc,ac,bc in product(cs,Ad,Cd):
            if px(xc)^pa(ac)!=t:continue
            av=[ac^mul(S[t],v) for v in V]
            xv=[xc^mul(R[t],v) for v in V]
            bv=[bc^mul(mul(S[t],xc),v)^h(i) for i,v in enumerate(V)]
            yv=[b^mul(a,x) for a,x,b in zip(av,xv,bv)]
            assert set(av)<=set(Ad) and set(xv)<=set(Xd)
            left=[L[a,b] for a,b in zip(av,bv)]
            right=[B[x,y] for x,y in zip(xv,yv)]
            for i in range(4):
                a,xx,b,y=av[i],xv[i],bv[i],yv[i]
                assert px(xx)^pa(a)==t and (a,xx,b) not in seen;seen.add((a,xx,b))
                yy=y^mul(a0,x0)^mul(a0,xx)
                assert yy==(b^mul(a,x0))^mul(a^a0,xx^x0)
                pa0,pb0,groups,E=Err[i]
                own=mm(agg(sc(c,left[u][l]) for u,l,c in pa0),agg(sc(c,right[u][l]) for u,l,c in pb0))
                terms=[sc(-1,own)]
                for G in groups:
                    term=mm(agg(sc(c,left[u][l]) for u,l,c in G),agg(sc(c,right[u][l]) for u,l,c in G))
                    terms.append(term)
                mutant=list(terms)
                for u,z,l,r,c in E:
                    sigma=px(xv[z])^pa(av[u])
                    delta=u^z; v=V[delta]
                    assert sigma==t^(t*(delta&1))
                    e=yv[z]^mul(av[u],xv[z])^bv[u]
                    assert e==mul(v,V[z])^h(z)^h(u)
                    if delta&1: assert sigma==0
                    key=(av[u],bv[u],xv[z],yv[z],l,r)
                    if key not in bank:bank[key]=mm(left[u][l],right[z][r])
                    terms.append(sc(-c,bank[key]))
                    mutant.append(sc(-c,mm(right[z][r],left[u][l])))
                    stats["ordered_bank_occurrences"]+=1
                want=agg(mm(left[i][l],right[i][l]) for l in range(w))
                assert agg(terms)==want
                stats["wrong_order_failures"]+=(agg(mutant)!=want)
                stats["ordered_m2_outputs"]+=1
            stats["packets"]+=1
    assert len(seen)==len(Ad)*len(Xd)*len(Cd)
    stats["literal_bank_keys_across_fixtures"]+=len(bank)
# Independently count the fixed type and aggregate same-type probabilities.
for s,u in product(range(1,8),repeat=2):
    # Field-inverse relation is not needed to check the rank probability;
    # enforce that the dependent cases on the two arms coincide.
    for r,v in product(range(1,8),repeat=2):
        if (s==u)!=(r==v):continue
        probs=[0,0]; aggregate=0
        for a,b in product(range(8),repeat=2):
            c=[(a&s).bit_count()%2,(a&u).bit_count()%2,
               (b&r).bit_count()%2,(b&v).bit_count()%2]
            if len(set(c))==1:probs[c[0]]+=1;aggregate+=1
        assert probs==([16,16] if s==u else [4,4])
        assert aggregate==(32 if s==u else 8)
        stats["two_projection_probability_controls"]+=1
out=dict(label_degree=7,local_dims=[4,4,7],tile_count=64,ring=ring,w=w,k=4,**stats)
(rt/"RR-SUNIT-PALETTE-TWO-PROJECTION-SEPARATION-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(out)
