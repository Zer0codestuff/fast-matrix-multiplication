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

rng=random.Random(271)
ncase=0;least={};pure_count=0;exact_shears=0;nonpure_peak=0
for s,t in [(12,1),(17,2),(24,3)]:
    N=3*s; orig=[]
    for i in range(s):
        for a,b,c in local():
            orig.append(tuple({3*i+j:x for j,x in v.items()} for v in (a,b,c)))
    T=literal(orig)
    want={}
    for j in range(s):
        for a,b in itertools.product(range(3),repeat=2):
            c=(a+b)%3
            want[(3*j+a,3*j+b,3*j+c)]=Q(2**((a+b)//3))
    assert T==want
    G=list(orig)
    for j in range(t):
        a,b,c=G[j];f=e(3*(j+1)+2)
        G[j]=(add(a,f),b,c);G.append((scale(f,-1),b,c))
    for _ in range(10):
        for rep in range(12):exact_shears+=flip(G,rng)
        assert literal(G)==T
        nonpure_peak=max(nonpure_peak,sum(len({i//3 for v in tr for i in v})>1 for tr in G))
        for repeat in range(5):
            idx=list(range(len(G)));rng.shuffle(idx)
            data={}; J=[]
            for j in idx:
                if append(data,G[j][0]):J.append(j)
            assert len(J)==N
            X=invrows([G[j][0] for j in J])
            Bs,Cs={},{}
            for i in idx:
                if i not in J:
                    append(Bs,G[i][1]);append(Cs,G[i][2])
            qm=[]
            for basis in [Bs,Cs]:
                rays=[]
                for i in range(s):
                    images=[rem(e(3*i+j),basis) for j in range(3)]
                    z=rank(images);assert z<=1
                    rays.append(next((sig(v) for v in images if v),()))
                qm.append(rays)
            clean=0
            for i in range(s):
                if not all(q[i] and q.count(q[i])==1 for q in qm):continue
                H=[j for j,x in enumerate(X) if any(k//3==i for k in x)]
                assert len(H)>=3
                if len(H)==3:
                    clean+=1
                    assert all({k//3 for v in G[J[j]] for k in v}=={i} for j in H)
            assert clean>=s-7*t
            least[s]=min(least.get(s,s),clean);pure_count+=clean;ncase+=1
assert nonpure_peak>0
print(json.dumps(dict(status='PASS',random_first_banks=ncase,exact_shears=exact_shears,
                      nonpure_slots_peak=nonpure_peak,verified_pure_fields_total=pure_count,
                      minimum_clean_field_counts=least),indent=2))
