#!/usr/bin/env python3
from itertools import product,combinations
from math import comb
import json, random

def grid(n):
    return list(product(range(3),repeat=n))

def transform(F,d,q,inv=False):
    G=grid(d); ans={u:0 for u in G}
    for v,val in F.items():
        for u in product(*[range(i+1) for i in v]):
            c=1
            for i,j in zip(v,u): c*=comb(i,j)*((-1)**(i-j) if inv else 1)
            ans[u]=(ans[u]+c*val)%q
    return ans

def label_product(A,B,d,q,omit_factorial=False):
    # Independent labelled subset engine, not multiset zeta's tensor columns.
    N=1<<(2*d)
    nu=[tuple(((s>>(2*i))&3).bit_count() for i in range(d)) for s in range(N)]
    aa=[[0]*(2*d+1) for _ in range(N)]
    bb=[[0]*(2*d+1) for _ in range(N)]
    for s,u in enumerate(nu):
        f=1 if omit_factorial else 2**u.count(2)
        aa[s][s.bit_count()]=f*A[u]%q
        bb[s][s.bit_count()]=f*B[u]%q
    for bit in range(2*d):
        for s in range(N):
            if s>>bit&1:
                t=s^(1<<bit)
                aa[s]=[(a+b)%q for a,b in zip(aa[s],aa[t])]
                bb[s]=[(a+b)%q for a,b in zip(bb[s],bb[t])]
    cc=[[sum(aa[s][j]*bb[s][k-j] for j in range(k+1))%q for k in range(2*d+1)] for s in range(N)]
    for bit in range(2*d):
        for s in range(N):
            if s>>bit&1:
                t=s^(1<<bit)
                cc[s]=[(a-b)%q for a,b in zip(cc[s],cc[t])]
    out={}
    for s,u in enumerate(nu):
        f=1 if omit_factorial else 2**u.count(2)
        y=cc[s][s.bit_count()]*pow(f,-1,q)%q
        assert u not in out or out[u]==y
        out[u]=y
    return out

def primary(A,B,d,q,omit_factorial=False,drop=False):
    b=0;t=q
    while t%3==0: t//=3;b+=1
    assert t==1
    aa=transform(A,d,q);bb=transform(B,d,q)
    C={u:0 for u in grid(d)}
    for j in range(min(b,d+1)):
        if drop and j>0: break
        for J in combinations(range(d),j):
            L=[i for i in range(d) if i not in J]
            for ab in product(((1,2),(2,1),(2,2)),repeat=j):
                da={};db={}
                for u in grid(len(L)):
                    x=[0]*d;y=[0]*d
                    for i,(l,r) in zip(J,ab):x[i]=l;y[i]=r
                    for i,k in zip(L,u):x[i]=y[i]=k
                    da[u]=aa[tuple(x)];db[u]=bb[tuple(y)]
                out=label_product(da,db,len(L),q,omit_factorial)
                for u,c in out.items():
                    for v in product((1,2),repeat=j):
                        y=[0]*d;w=c
                        for i,k in zip(L,u):y[i]=k
                        for i,k,(l,r) in zip(J,v,ab):
                            y[i]=k;w*=((-3,-3) if l+r==3 else (9,6))[k-1]
                        y=tuple(y);C[y]=(C[y]+w)%q
    return transform(C,d,q,True)

def direct(A,B,d,q):
    G=grid(d)
    return {u:sum(A[v]*B[tuple((x-y)%3 for x,y in zip(u,v))] for v in G)%q for u in G}

def ordered_prod(a,b,q):
    return tuple(sum(a[i*2+k]*b[k*2+j] for k in range(2))%q for i,j in product(range(2),repeat=2))

rng=random.Random(266)
tested=0;bad_factorial=0;bad_overflow=0
for d,q in [(0,3),(1,3),(2,3),(2,9),(3,9),(3,27),(3,81),(4,243)]:
    A={u:rng.randrange(q) for u in grid(d)}
    B={u:rng.randrange(q) for u in grid(d)}
    D=direct(A,B,d,q)
    assert primary(A,B,d,q)==D
    tested+=3**d
    if d:
        bad_factorial+=sum(D[u]!=v for u,v in primary(A,B,d,q,True).items())
        bad_overflow+=sum(D[u]!=v for u,v in primary(A,B,d,q,False,True).items())
assert bad_factorial and bad_overflow

crt_count=wrong_order=0
for h,q,d in [(6,3,2),(18,9,2),(45,9,2),(108,27,3),(15,3,2)]:
    hp=h//q
    coeffs=[{u:rng.randrange(h) for u in grid(d)} for k in range(2)]
    es=[[],[]]
    for e in range(2):
        data={};reverse={}
        for u in grid(d):
            a=[rng.randrange(h) for _ in range(4)]
            b=[rng.randrange(h) for _ in range(4)]
            data[u]=ordered_prod(a,b,h)
            reverse[u]=ordered_prod(b,a,h)
        es[e]=[data,reverse]
    c0=hp*pow(hp,-1,q);c1=q*pow(q,-1,hp)
    assert (c0*c0-c0)%h==(c1*c1-c1)%h==c0*c1%h==0 and (c0+c1)%h==1
    for v in range(4):
        reconstructed={u:0 for u in grid(d)}
        target={u:0 for u in grid(d)}
        flipped={u:0 for u in grid(d)}
        for e in range(2):
            B={u:t[v] for u,t in es[e][0].items()}
            D={u:t[v] for u,t in es[e][1].items()}
            X=primary(coeffs[e],B,d,q)
            Y=direct(coeffs[e],B,d,hp)
            Z=direct(coeffs[e],B,d,h)
            W=direct(coeffs[e],D,d,h)
            for u in target:
                reconstructed[u]=(reconstructed[u]+c0*X[u]+c1*Y[u])%h
                target[u]=(target[u]+Z[u])%h
                flipped[u]=(flipped[u]+W[u])%h
        assert reconstructed==target
        wrong_order+=sum(reconstructed[u]!=flipped[u] for u in target)
        crt_count+=3**d
assert wrong_order
print(json.dumps(dict(status='PASS',primary_slots=tested,composite_matrix_entries=crt_count,
                      dropped_factorial_mismatches=bad_factorial,dropped_overflow_mismatches=bad_overflow,
                      bank_product_order_reversal_mismatches=wrong_order),indent=2))
