#!/usr/bin/env python3
from collections import defaultdict
from fractions import Fraction as Q
import itertools,json,random

def add(a,b,z=Q(1)):
    c=defaultdict(Q,a)
    for k,v in b.items():c[k]+=z*v
    return {k:x for k,x in c.items() if x}
def scale(a,z):return add({},a,z)
def e(i):return {i:Q(1)}
def append(bs,v):
    v=dict(v)
    while v:
        k=min(v)
        if k not in bs:bs[k]=scale(v,1/v[k]);return True
        v=add(v,bs[k],-v[k])
    return False
def rank(V):
    b={}
    for v in V:append(b,v)
    return len(b)
def rem(v,b):
    v=dict(v)
    for k in sorted(b):
        if k in v:v=add(v,b[k],-v[k])
    return v
def invrows(V):
    n=len(V); A=[{**a,n+i:Q(1)} for i,a in enumerate(V)]
    for j in range(n):
        k=next(k for k in range(j,n) if A[k].get(j,0))
        A[j],A[k]=A[k],A[j]
        A[j]=scale(A[j],1/A[j][j])
        for k in range(n):
            if k!=j and A[k].get(j,0):A[k]=add(A[k],A[j],-A[k][j])
    return [{i:r.get(n+j,Q(0)) for i,r in enumerate(A) if r.get(n+j,0)} for j in range(n)]
def sig(v):
    return tuple(sorted(scale(v,1/v[min(v)]).items())) if v else ()
def mulpoly(a,b):
    c=defaultdict(Q)
    for j,x in a.items():
        for k,y in b.items():c[j+k]+=x*y
    return {k:v for k,v in c.items() if v}
def local():
    nodes=[0,1,-1,2];pol=[]
    for a in nodes:
        r=e(0)
        for b in nodes:
            if a!=b:r=mulpoly(r,scale(add(e(1),e(0),-b),Q(1,a-b)))
        pol.append(r)
    extra=e(4)
    for a,r in zip(nodes,pol):extra=add(extra,r,-a**4)
    # x^3=2, fixed cubic field over Q.
    def red(v):
        r={}
        for i,z in v.items():r=add(r,e(i%3),z*2**(i//3))
        return r
    return [(v,v,red(r)) for a,r in zip(nodes,pol)
            for v in [{i:Q(a)**i for i in range(3) if Q(a)**i}]]+[(e(2),e(2),red(extra))]
def literal(tape):
    T=defaultdict(Q)
    for a,b,c in tape:
        for i,j,k in itertools.product(a,b,c):T[i,j,k]+=a[i]*b[j]*c[k]
    return {k:x for k,x in T.items() if x}
def flip(tape,rng):
    # Randomly use one of the common-ray ordinary shears, exact over Q.
    g=defaultdict(list)
    for j,t in enumerate(tape):
        for k in range(3):g[k,sig(t[k])].append(j)
    opts=[(k,i,j) for (k,r),idx in g.items() for i,j in itertools.combinations(idx,2)]
    rng.shuffle(opts)
    for k,i,j in opts:
        f=list(tape[i]);h=list(tape[j]);u,v=[a for a in range(3) if a!=k]
        x=min(f[k]); z=h[k][x]/f[k][x]
        h[k]=f[k];h[u]=scale(h[u],z)
        lam=Q(rng.choice([-3,-2,-1,1,2,3]),rng.choice([1,2]))
        f[u]=add(f[u],h[u],lam);h[v]=add(h[v],f[v],-lam)
        if f[u] and h[v]:
            tape[i],tape[j]=tuple(f),tuple(h);return True
    return False


def purity(G,s,J,t):
    X=invrows([G[j][0] for j in J])
    Bs,Cs={},{}
    for j,z in enumerate(G):
        if j not in J:
            append(Bs,z[1]);append(Cs,z[2])
    qm=[]
    for basis in [Bs,Cs]:
        rays=[]
        for i in range(s):
            images=[rem(e(3*i+j),basis) for j in range(3)]
            assert rank(images)<=1
            rays.append(next((sig(v) for v in images if v),()))
        qm.append(rays)
    L=[{j for j,z in enumerate(q) if not z} for q in qm]
    regular=set(range(s))-L[0]-L[1]
    classes=defaultdict(list)
    for i in regular:classes[(qm[0][i],qm[1][i])].append(i)
    good=[]
    for i in regular:
        if len(classes[(qm[0][i],qm[1][i])])>1:continue
        if any(qm[0][i]==qm[0][j] for j in L[1]-L[0]):continue
        if any(qm[1][i]==qm[1][j] for j in L[0]-L[1]):continue
        good.append(i)
    assert len(good)>=s-2*t
    extra=0;good_cases=[]
    for i in good:
        I=[j for j,v in enumerate(X) if any(k//3==i for k in v)]
        assert len(I)>=3
        extra+=len(I)>3
        assert all({k//3 for v in G[J[j]][1:] for k in v}=={i} for j in I)
        good_cases.append((i,len(I)))
    return len(good),extra,good_cases

def direct(s):
    return [tuple({3*i+j:x for j,x in v.items()} for v in uvw)
            for i in range(s) for uvw in local()]

# Deliberate example: a mixed first arm sees a good field twice,
# which must not be excluded by demanding exactly three basis vectors.
G=direct(2);S=literal(G)
a,b,c=G[0]; al=G[5][0]
G[0]=(add(a,al),b,c);G.append((scale(al,-1),b,c))
assert literal(G)==S
found=None
for J in itertools.combinations(range(len(G)),6):
    if 0 not in J or len(G)-1 not in J:continue
    if rank([G[j][0] for j in J])!=6:continue
    z,extra,detail=purity(G,2,J,1)
    if extra:
        found=detail;break
assert found is not None

rng=random.Random(272)
stats=[]
for s,t in [(9,1),(13,2),(21,3),(24,4)]:
    N=3*s;G=direct(s);S=literal(G)
    for j in range(t):
        a,b,c=G[j];al=G[5*(j+1)][0]
        G[j]=(add(a,al),b,c);G.append((scale(al,-1),b,c))
    cnt=extra=nl=0
    for _ in range(10):
        for r in range(10):flip(G,rng)
        assert literal(G)==S
        nl=max(nl,sum(len({k//3 for v in u for k in v})>1 for u in G))
        for _ in range(4):
            ix=list(range(len(G)));rng.shuffle(ix)
            bb={};J=[j for j in ix if append(bb,G[j][0])]
            z,ne,_=purity(G,s,J,t)
            cnt+=z;extra+=ne
    stats.append(dict(fields=s,slack=t,sampled_first_banks=40,certified_good_fields=cnt,
                      overfull_good_fields=extra,mixed_slots_peak=nl))
print(json.dumps(dict(status='PASS',deliberate_overfull_good=found,fixtures=stats),indent=2))
