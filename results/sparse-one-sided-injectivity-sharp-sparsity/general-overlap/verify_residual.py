#!/usr/bin/env python3
# Exact actual residuals with cross-branch outer collisions.
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, comb
import json, random
rng=random.Random(2612271350)
ct=Counter()
z=(F(0),F(0))
def add(a,b): return (a[0]+b[0],a[1]+b[1])
def mul(a,b): return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a): return (a[0],-a[1])
def scale(a,t): return (a[0]*t,a[1]*t)
def sq(a): return a[0]*a[0]+a[1]*a[1]
def div(a,b): return scale(mul(a,conj(b)),1/F(sq(b)))
def vadd(*vs):
    out=defaultdict(lambda:z)
    for v in vs:
        for c,a in v.items():out[c]=add(out[c],a)
    return dict(out)
def vscale(v,t):return {c:scale(a,t) for c,a in v.items()}
def norm(v):return sum(sq(a) for a in v.values())
def inner_re(a,b):return sum(mul(conj(x),b.get(c,z))[0] for c,x in a.items())

def check(s,ms,q,rep):
    root={j:(1,1) for j in range(s)}; rows={0:root}; banks=[]; private=s+max(ms)
    M=norm(root)
    for j,m in enumerate(ms):
        bank=[]
        perm=list(range(m));rng.shuffle(perm)
        for t in range(m):
            i=len(rows);bank.append(i)
            # Cross-branch leaves deliberately meet one common outer label;
            # within-branch these labels are distinct. Extra labels are private.
            a=rng.randrange(2,7)
            v={j:(a,a),s+perm[t]:(a,0) if rep==0 else (rng.randrange(-a,a+1),rng.randrange(-a,a+1))}
            if s>=3: v[private]=(rng.randrange(-a,a+1),0);private+=1
            if F(sq(v[j]),norm(v))<F(1,s):v={j:v[j],s+perm[t]:(a,0)}
            v={c:u for c,u in v.items() if u!=(0,0)}
            assert F(sq(v[j]),norm(v))>=F(1,s)
            rows[i]=v
        banks.append(bank)
    for a,b in combinations(rows,2):
        assert len(set(rows[a])&set(rows[b]))<=1
        ct['actual_C4_free_pairs']+=1
    Z={};xs={};groups=[];mu=[];diag=[]
    for j,bank in enumerate(banks):
        m=len(bank);seen=set()
        for i in bank:
            x=div(scale(conj(root[j]),F(-1,q)),conj(rows[i][j]));xs[i]=x
            assert not seen&(set(rows[i])-{j});seen.update(set(rows[i])-{j})
            Z[i]={c:mul(conj(v),x) for c,v in rows[i].items() if c!=j}
            assert norm(Z[i])<=F(M,q*q)
            ct['literal_full_reservoir_vector_guards']+=1
        e=vscale(vadd(*(Z[i] for i in bank)),F(q,m));mu.append(e)
        assert norm(e)<=F(M,m)
        L=list(combinations(bank,q)); groups.append(L)
        d=sum(norm(vadd(*(Z[i] for i in J))) for J in L)/len(L);diag.append(d)
        assert d<=F(M,q)
        ct['exact_mean_and_diagonal_guards']+=1
    rhs=sum(diag)+2*sum(inner_re(mu[a],mu[b]) for a,b in combinations(range(s),2))
    assert rhs<=F(s*M,q)+F(s*(s-1)*M,min(ms))
    acc=F(0)
    for Ls in product(*groups):
        v0={c:conj(a) for c,a in root.items()}
        v=vadd(v0,*({c:mul(conj(a),xs[i]) for c,a in rows[i].items()} for L in Ls for i in L))
        w=vadd(*(Z[i] for L in Ls for i in L))
        assert all(v.get(j,z)==z for j in root)
        assert {c:a for c,a in v.items() if a!=z}=={c:a for c,a in w.items() if a!=z}
        acc+=norm(v)
        collision=sum(len(set(rows[i])-{j}) for j,L in enumerate(Ls) for i in L)>len({c for j,L in enumerate(Ls) for i in L for c in rows[i] if c!=j})
        ct['literal_actual_residual_products']+=1
        ct['literal_overlapping_outer_cases']+=int(collision)
    assert acc/prod(len(g) for g in groups)==rhs
    ct['exact_expected_residual_identities']+=1
for s in (2,3,4,5):
    for rep in range(2):
        for q in (1,2):
            for m in (2,3,4):
                ms=[m+(j%2 if m<4 else 0) for j in range(s)]
                if prod(comb(v,q) for v in ms)<=1200: check(s,ms,q,rep)
assert ct['literal_overlapping_outer_cases']>100
print(json.dumps(dict(sorted(ct.items())),indent=2,sort_keys=True))
