#!/usr/bin/env python3
"""Binary polar chart Fourier on proper type-preserving subgroup; all 4096
outputs checked over M2(F5), and a forbidden larger chart symmetry falsified."""
from itertools import product
from collections import defaultdict, Counter
from pathlib import Path
from random import Random
import json

Q=16
K=range(Q)
def km(a,b):
    s=0
    while b:
        if b&1:s^=a
        a<<=1
        if a&Q:a^=0b10011
        b>>=1
    return s
def dot(a,b):return (a&b).bit_count()%2
V=sorted(x for x in K if km(km(x,x),km(x,x))==x)
vb=V[1:3]
Vcoord={0:0,vb[0]:1,vb[1]:2,vb[0]^vb[1]:3}
assert len(Vcoord)==len(V)==4
P0=next(sorted(km(z,v) for v in V) for z in K if z and not {km(z,v) for v in V} & (set(V)-{0}))
pi_fn=next(f for f in K if f and not any(dot(f,h) for h in P0))
Pi=lambda x:dot(pi_fn,x)
T=lambda a,x:Pi(a^x)
scal=[s for s in K if s and not {km(s,v) for v in V}&(set(P0)-{0})]
choices=[(s,r) for s,r in product(scal,repeat=2) if s!=r and all(Pi(km(s^r,v))==0 for v in V)]
steer={0:choices[0],1:next((s,r) for s,r in choices if set((s,r)).isdisjoint(choices[0]))}
polar=lambda v: km(*vb) if Vcoord[v]==3 else 0
P=P0  # P0 was chosen in ker pi for this nontrivial fixture.
pb=P[1:3]
charidx={0:0,pb[0]:1,pb[1]:2,pb[0]^pb[1]:3}
quot=lambda a:min(a^h for h in P0)

def pack(a,x):return a|x<<4
def unpack(e):return e%16,e//16
pair=lambda g:((g[0],g[2]),(g[1],g[2]^km(g[0],g[1])))
def TL(A,X,B,p):
    a,b=p;return a^A,b^km(X,a)^B
def TR(A,X,B,p):
    x,y=p;return x^X,y^km(A,x)^km(A,X)^B
def act(A,X,B,g):
    (a,b),x=TL(A,X,B,(g[0],g[2])),g[1]^X
    return a,x,b
def normal(i,bar,c):
    a,b=i
    D=a^bar
    return (D,D,b^km(D,bar)^(km(D,D) if c else 0))
def shear(h,bar,c):
    return (h if c else 0,0 if c else h,km(h,bar))

slopes0={pack(a,x) for a,x in product(K,repeat=2) if T(a,x)==0}
W0={pack(a,x) for a,x in product(P0,repeat=2)}
chart={}
for t,(s,r) in steer.items():
    line={pack(km(s,v),km(r,v)) for v in V}
    assert line<=slopes0 and line&W0=={0}
    W=set(W0); span={l^w for l,w in product(line,W)}
    for q in sorted(slopes0):
        if q not in span:
            W|={w^q for w in W}
            span={l^w for l,w in product(line,W)}
    assert span==slopes0 and line&W=={0}
    rt=min(pack(a,x) for a,x in product(K,repeat=2) if T(a,x)==t)
    for w in W:
        a0,x0=unpack(rt^w)
        for v in V:
            ax=(a0^km(s,v),x0^km(r,v))
            assert ax not in chart
            chart[ax]=(a0,x0,v)
assert len(chart)==Q**2

edges=list(product(K,repeat=3))
match={}
for g in edges:
    a,x,b=g
    s,r=steer[T(a,x)]
    a0,x0,v=chart[a,x]
    u=km(s,r)
    dis=lambda v:km(km(s,x0),v)^km(u,polar(v))
    beta=b^dis(v)
    match[g]=tuple(sorted((a0^km(s,h),x0^km(r,h),beta^dis(h)) for h in V))
assert len(set(match.values()))*len(V)==len(edges)
large_counterexample=next((A,g) for A in K if A not in P0 for g in edges
    if tuple(sorted(act(A,A,0,q) for q in match[g]))!=match[act(A,A,0,g)])

M=5
rand=Random(5194671)
vertices=list(product(K,repeat=2))
A={i:[tuple(rand.randrange(M) for m in range(4)) for l in range(2)] for i in vertices}
B={i:[tuple(rand.randrange(M) for m in range(4)) for l in range(2)] for i in vertices}
zero=(0,)*4
sc=lambda s,a:tuple(s*x%M for x in a)
def ma(a,b):return tuple((x+y)%M for x,y in zip(a,b))
def mm(a,b):return tuple(sum(a[2*i+k]*b[2*k+j] for k in range(2))%M for i,j in product(range(2),repeat=2))
def msum(a):
    s=zero
    for v in a:s=ma(s,v)
    return s
def four(f,h):return 1 if dot(f,charidx[h])==0 else -1
assert any(mm(A[i][0],B[i][0])!=mm(B[i][0],A[i][0]) for i in vertices)

routes=[{},{}]
bank=[{},{}]
for g in edges:
    i,j=pair(g)
    routes[0][g]=tuple((i,pair(q)[1]) for q in match[g] if q!=g)
    routes[1][g]=tuple((pair(q)[0],j) for q in match[g] if q!=g)
    for c in range(2):
        for l,r in routes[c][g]:
            if (l,r) not in bank[c]:
                bank[c][l,r]=(mm(ma(A[l][0],sc(-1,A[l][1])),B[r][0]) if c==0
                              else mm(A[l][0],ma(B[r][0],B[r][1])))
corrections=[{},{}]
counts=Counter()
for c in range(2):
    for bar in sorted(set(map(quot,K))):
        bar0=(bar,0)
        # Uniform chart orbit of opposite endpoint, by residual and coset.
        norm_orbits=sorted({(quot(p[0]),p[1]^km(bar,p[0])) for l,r in bank[c]
                     if (r if c else l)==bar0 for p in (l if c else r,)})
        norm_g=lambda z:(z,bar,km(z,bar)) if c else (bar,z,0)
        C={}
        for z in sorted(set(map(quot,K))):
            g=norm_g(z)
            d=Counter()
            for l,r in routes[c][g]:
                p=l if c else r
                d[quot(p[0]),p[1]^km(bar,p[0]),p[0]^quot(p[0])]+=1
            C[z]=d
        for i in vertices:
            if quot(i[0])!=bar:continue
            U=normal(i,bar,c)
            assert (TR(*U,bar0) if c else TL(*U,bar0))==i
            fbank={}; occ=set()
            for e,b in norm_orbits:
                vals={}
                for h in P:
                    p=(e^h,b^km(bar,e^h))
                    key=(TL(*U,p),i) if c else (i,TR(*U,p))
                    vals[h]=bank[c][key]
                    occ.add(key)
                for f in range(len(P)):
                    fbank[e,b,f]=msum(sc(four(f,h),vals[h]) for h in P)
            assert occ=={(l,r) for l,r in bank[c] if (r if c else l)==i}
            counts[f"orbits_{c}"]+=len(occ)
            for z,d in C.items():
                gh=norm_g(z)
                yf={f:msum(sc(sum(d[e,b,h]*four(f,h) for h in P),fbank[e,b,f])
                              for e,b in norm_orbits) for f in range(len(P))}
                for h in P:
                    s=shear(h,bar,c)
                    g=act(*U,act(*s,gh))
                    # Exact keys, not only data values.
                    keys={(TL(*U,TL(*s,l)),TR(*U,TR(*s,r))) for l,r in routes[c][gh]}
                    assert keys==set(routes[c][g])
                    counts[f"routes_{c}"]+=len(keys)
                    a=sc(pow(len(P),-1,M),msum(sc(four(f,h),y) for f,y in yf.items()))
                    assert a==msum(bank[c][k] for k in routes[c][g])
                    assert g not in corrections[c]
                    corrections[c][g]=a
                    counts[f"convolutions_{c}"]+=1
cache={}
for g in edges:
    i,j=pair(g); hyp=match[g]
    if hyp not in cache:
        sa=msum(A[pair(q)[0]][0] for q in hyp)
        sb=msum(B[pair(q)[1]][0] for q in hyp)
        cache[hyp]=sa,sb,mm(sa,sb)
    sa,sb,S=cache[hyp]
    ga=ma(ma(sa,sc(-1,A[i][0])),A[i][1])
    gb=ma(ma(sb,sc(-1,B[j][0])),sc(-1,B[j][1]))
    got=msum((S,sc(-1,mm(ga,gb)),sc(-1,corrections[0][g]),sc(-1,corrections[1][g])))
    assert got==ma(mm(A[i][0],B[j][0]),mm(A[i][1],B[j][1]))
    counts["ordered_outputs"]+=1
out={"label":"GF(16)","data":"M2(F5)","V":V,"P0":P0,"pi_parity":pi_fn,
     "steer":steer,"outside_P0_falsifier":large_counterexample,
     "counts":dict(counts),"matches":len(cache),"banks":list(map(len,bank))}
Path(__file__).with_name("RR-BINARY-WIDTH2-CHART-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
