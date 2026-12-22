#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,json

def rank(a):
    bas={}
    for v in a:
        v=list(map(Q,v))
        for j in range(len(v)):
            z=v[j]
            if z:
                if j not in bas:
                    bas[j]=[x/z for x in v];break
                v=[x-z*w for x,w in zip(v,bas[j])]
    return len(bas)

def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def neg(a):return tuple(-x for x in a)
def E(k,n):return tuple(int(i==k) for i in range(n))

def basis_fixtures(ds):
    # For rank-union testing, the two banks of the standard optimal
    # finite-node evaluation algorithm (including one ∞) suffice.
    n=sum(ds);out=[]
    for i,d in enumerate(ds):
        lo=sum(ds[:i])
        for a in range(2*d-2):
            v=tuple((a**(k-lo) if lo<=k<lo+d else 0) for k in range(n))
            out.append((v,v))
        v=E(lo+d-1,n)
        out.append((v,v))
    return out

cases=0;fixtures=[]
for ds in [(1,1,1),(3,3),(1,2,3),(2,2,2)]:
    banks=basis_fixtures(ds);r=len(banks)
    for i,d in enumerate(ds):
        lo=sum(ds[:i]);hi=lo+d
        best=4*r; mins=[]
        L=[a[lo:hi] for a,b in banks];R=[b[lo:hi] for a,b in banks]
        for c in range(1<<r):
            U=[j for j in range(r) if c>>j&1]
            rr1=rank([L[j] for j in U]);rr2=rank([R[j] for j in U])
            val=r-len(U)+rr1+rr2
            if val<best:best=val;mins=[]
            if val==best:mins.append((U,rr1,rr2))
            cases+=1
        assert best==2*d-1
        for U,rr1,rr2 in mins:
            assert rr1==rr2==0
            assert len(U)==r-(2*d-1)
        fixtures.append(dict(degrees=ds,field=d,union_min=best,minimizers=len(mins)))

# Exact projective Toom output filters: construct over Q and reduce by f(5+w).
def conv(a,b):
    v=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):v[i+j]+=x*y
    return v
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mulsc(a,t):return [x*t for x in a]
def rem(a):
    v=list(a)+[Q(0)]*max(0,3-len(a))
    for j in range(len(v)-1,2,-1):
        for i,s in enumerate((-91,-63,-14)):v[j-3+i]+=s*v[j]
    return v[:3]
def vp(c,p):
    if not c:return float('inf')
    u,v=c.numerator,c.denominator;j=0
    while u%p==0:u//=p;j+=1
    while v%p==0:v//=p;j-=1
    return j
nodes=[0,1,-1,2]
weights=[]
for a in nodes:
    l=[Q(1)]
    for b in nodes:
        if b!=a:l=mulsc(conv(l,[Q(-b),Q(1)]),Q(1,a-b))
    weights.append(l)
inf=[Q(0)]*4+[Q(1)]
for a,l in zip(nodes,weights):inf=add(inf,mulsc(l,-a**4))
weights=[rem(w) for w in weights+[inf]]
for i in range(3):
    for j in range(3):
        v=[Q(0)]*3
        for a,w in zip(nodes,weights):v=add(v,mulsc(w,a**(i+j)))
        if i==j==2:v=add(v,weights[-1])
        assert v==rem([Q(0)]*(i+j)+[Q(1)])
for q in (2,3):
    assert min(vp(c,q) for w in weights for c in w)==-1
vals=[min(3*vp(c,7)+i for i,c in enumerate(w)) for w in weights]
assert sorted(vals)==[0,1,1,1,1]
print(json.dumps(dict(status='PASS',independent_subset_rank_checks=cases,
                      equality_witnesses=fixtures,p7_normalized_toom_output_valuations=vals),indent=2))
