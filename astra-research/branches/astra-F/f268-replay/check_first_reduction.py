#!/usr/bin/env python3
from collections import defaultdict
from fractions import Fraction as Q
import itertools,json,random
N=3
J,JP,K=range(3)
P,X,H1,H2=range(3,7)
B=3
star=[(X,K),(J,B),(JP,B),(K,B)]
tau=len(star);cstar=tau+1;r=N+tau
def e(i):return {i:Q(1)}
def add(a,b,z=Q(1)):
    t=defaultdict(Q,a)
    for i,x in b.items():t[i]+=z*x
    return {i:x for i,x in t.items() if x}
def scale(a,z):return add({},a,z)
def same(a,b):
    if not a or set(a)!=set(b):return False
    k=min(a)
    return all(a[i]*b[k]==b[i]*a[k] for i in a)
def ident(ts):
    t=defaultdict(Q)
    for A,B,C in ts:
        for i,j,k in itertools.product(A,B,C):t[i,j,k]+=A[i]*B[j]*C[k]
    return {u:x for u,x in t.items() if x}
def build(u,y,aug=False):
    assert not u*y
    XX={P:{J:1,JP:-1},X:{K:u},H1:{J:-1,JP:1},H2:{J:-1,K:1}}
    out=[]
    for j in range(N):
        A=add(e(j),{i:Q(x[j]) for i,x in XX.items() if x.get(j,0)})
        out.append((A,add(e(j),e(B),Q(y)),e(0)))
    for k,(i,j) in enumerate(star,1):
        a=u if i==X else y
        out.append((e(i),e(j),add(e(k),e(0),Q(-a))))
    if aug:
        A=out[J][0]
        if y:
            out[J]=(A,out[J][1],add(e(0),e(cstar)))
        else:
            out.append((A,add(e(J),e(B)),e(cstar)))
    return out
S=ident(build(1,0));Splus=ident(build(0,1,True))
assert ident(build(0,1))==S and ident(build(1,0,True))==Splus
assert sum(a.get(P,0)*b.get(B,0)*c.get(0,0) for a,b,c in build(0,1))==0
assert any(a.get(P,0)*b.get(B,0) for a,b,c in build(0,1))

def solve(rows,b):
    A=[list(rr)+[v] for rr,v in zip(rows,b)]
    n=len(rows)
    for i in range(n):
        k=next((k for k in range(i,n) if A[k][i]),None)
        if k is None:return
        A[i],A[k]=A[k],A[i]
        z=A[i][i];A[i]=[x/z for x in A[i]]
        for k in range(n):
            if k!=i and A[k][i]:
                z=A[k][i];A[k]=[x-z*y for x,y in zip(A[k],A[i])]
    return [A[i][-1] for i in range(n)]
def read(ts,piv,full=False):
    coeff=solve([[ts[j][2].get(k,Q(0)) for k in range(1,tau+1)] for j in piv],
                [-ts[j][2].get(0,Q(0)) for j in piv])
    if coeff is None:return
    W=defaultdict(Q)
    for a,b,c in ts:
        z=sum(x*c.get(k,0) for k,x in enumerate([1]+coeff))
        for i,h in a.items():
            for j,g in b.items():W[i,j]+=z*h*g
    for i in range(N):
        for j in range(N):
            assert W[i,j]==int(i==j)
    return dict(W) if full else tuple(W[i,B] for i in range(N))
rng=random.Random(268)
def flip(ts):
    choices=[(i,j,k) for i in range(len(ts)) for j in range(i) for k in range(3)
             if same(ts[i][k],ts[j][k])]
    rng.shuffle(choices)
    for i,j,z in choices:
        u,v=[k for k in range(3) if k!=z]
        f,g=list(ts[i]),list(ts[j]);t=min(f[z])
        q=g[z][t]/f[z][t]
        g[z]=f[z];g[u]=scale(g[u],q)
        lam=Q(rng.choice([-3,-2,-1,1,2,3]),rng.choice([1,2]))
        f[u]=add(f[u],g[u],lam);g[v]=add(g[v],f[v],-lam)
        if not f[u] or not g[v]: continue
        T=list(ts);T[i],T[j]=tuple(f),tuple(g)
        assert ident(T)==ident(ts)
        return T
    return ts
reads=0; zero_b=0; nonzero_b=0
for u,y in [(1,0),(-2,0),(0,1)]:
    ts=build(u,y)
    for _ in range(50):
        assert len(ts)==r and ident(ts)==S
        for piv in itertools.combinations(range(r),tau):
            Y=read(ts,piv)
            if Y is not None:
                reads+=1
                if any(Y):nonzero_b+=1
                else:
                    zero_b+=1
                    assert not any(a.get(P,0)*b.get(B,0) for a,b,c in ts)
        ts=flip(ts)

# Generalized 3→2 reductions, one for each common leg, after deleting
# c* (which mixes with e0 in the explicit augmented target).
def project(ts):
    return [(a,b,{j:z for j,z in c.items() if j!=cstar}) for a,b,c in ts]
def trans(T): return [(b,a,c) for a,b,c in T]
def split_and_reduce(T,i,j,w,u,v):
    # Old pair with common w, resultant "large" triple changes the
    # whole opposite-bank residual, not only a direct duplicate merge.
    assert same(T[i][w],T[j][w])
    a,b=list(T[i]),list(T[j]);t=min(a[w])
    z=b[w][t]/a[w][t]
    b[w]=a[w];b[u]=scale(b[u],z)
    x=list(a);x[u]=add(a[u],b[u])
    y=list(a);y[u]=add({},b[u],Q(-1))
    old=[z for t,z in enumerate(T) if t not in (i,j)]+[tuple(x),tuple(y),tuple(b)]
    # y[u] = -b[u]. Use x[u]=a[u]+b[u] as the other kept factor, remove y.
    # This first rewriting gives back a_u only if opposite factors align.
    # Instead remove b and update y's opposite factor by its negative.
    y[v]=add(y[v],b[v],Q(-1))
    new=[z for t,z in enumerate(T) if t not in (i,j)]+[tuple(x),tuple(y)]
    assert ident(old)==ident(new)==ident(T)
    return old,new
E=build(0,1,True)
cases=[]
# Common A is the transpose of the common-B chart; transpose back for
# readback so all checks use the same explicit anchor and outer labels.
for i,j,w,u,v in [(r-2,r-1,0,1,2),(r-2,r-1,1,0,2),(1,2,2,0,1)]:
    old,new=split_and_reduce(trans(E) if w==0 else E,i,j,w,u,v)
    if w==0:old,new=trans(old),trans(new)
    assert len(old)==r+1 and len(new)==r
    po,pn=project(old),project(new)
    assert ident(po)==ident(pn)==S
    matches=0
    for p0 in itertools.combinations(range(r+1),tau):
        Y0=read(po,p0)
        if Y0 is None:continue
        for p1 in itertools.combinations(range(r),tau):
            # force equality on every untouched ray expected in alignment
            if (set(p0)&set(range(r-2)))!=(set(p1)&set(range(r-2))):continue
            Y1=read(pn,p1)
            if Y1 is not None:
                if w!=2:
                    W0,W1=read(po,p0,True),read(pn,p1,True)
                    V={z:W1.get(z,0)-W0.get(z,0) for z in set(W0)|set(W1)}
                    # Every 2×2 minor of the readback difference vanishes.
                    for a,b in itertools.combinations(range(7),2):
                        for c,d in itertools.combinations(range(4),2):
                            assert V.get((a,c),0)*V.get((b,d),0)==V.get((a,d),0)*V.get((b,c),0)
                if w==2 and all(po[z][2] in [t[2] for t in pn] for z in p0):
                    # Only compare the exact same pivot when it is present.
                    lookup=tuple(next(j for j,t in enumerate(pn) if t[2]==po[z][2]) for z in p0)
                    assert read(pn,lookup)==Y0
                matches+=1
    assert matches
    cases.append(dict(common_leg=w,exact_prepost_star_readbacks=matches))

print(json.dumps(dict(status='PASS',total_minimum_readbacks=reads,zero_b_dyad_free=zero_b,
                      positive_nonzero_b_readbacks=nonzero_b,full_reductions=cases,
                      rank_target_minimum=r),indent=2))
