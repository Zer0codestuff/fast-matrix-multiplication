#!/usr/bin/env python3
"""Exhaust Laurent monomials of sharp width-three projected border tape."""
from collections import Counter
import json
from itertools import product
from pathlib import Path
from random import Random

def one(k):
    X=range(k)
    P0=[(j,0,1,j) for j in X]
    P1=[(j,1,1,-j) for j in X]
    Q0=[(j,0,1,0) for j in X]
    Q1=[(j,1,1,0) for j in X]
    stable_count=0; raw_count=0; poscount=0;cross_uses=0;bank=set()
    max_cross_neg=0
    for i in X:
        L=[(i,2,1,0)]; R=[(i,2,1,0)]
        for j in X:
            if j<i:L.append((j,0,-1,j-i));R.append((j,0,1,0))
            if j>i:L.append((j,1,-1,i-j));R.append((j,1,1,0))
        c=Counter()
        for G,H,d in [(P0,Q0,-i),(P1,Q1,i),(L,R,0)]:
            for (j,a,x,v),(h,b,y,z) in product(G,H):
                c[j,a,h,b,v+z+d]+=x*y;raw_count+=1
        c={e:s for e,s in c.items() if s}
        diag={e:s for e,s in c.items() if e[0]==e[2]}
        cross={e:s for e,s in c.items() if e[0]!=e[2]}
        assert diag==dict({(i,a,i,a,0):1 for a in range(3)}|
                         {(j, int(j<i), j, int(j<i),abs(j-i)):1 for j in X if j!=i})
        stable_count+=sum(e[-1]==0 for e in diag)
        poscount+=sum(e[-1]>0 for e in diag)
        assert not any(e[-1]<0 for e in diag)
        # Bank buys each literal tuple once, scalar routing absorbs all exponents.
        bank.update(e[:4] for e in cross)
        cross_uses+=len(cross)
        max_cross_neg=min(max_cross_neg,min([e[-1] for e in cross]+[0]))
    assert stable_count==3*k
    return dict(k=k,private_count=k+2,expanded_laurent_coefficients=raw_count,
                stable_diagonal_coefficients=stable_count,
                vanishing_diagonal_coefficients=poscount,
                bank_uses=cross_uses,bank_literal_keys=len(bank),
                minimum_cross_exponent=max_cross_neg)

def verify_tangents():
    rnd=Random(5190907)
    count=0;killed=0
    for p,w,_ in product((2,3,7),(3,4,5),range(80)):
        u=[rnd.randrange(p) for _ in range(w)];v=[rnd.randrange(p) for _ in range(w)]
        u[0]=v[0]=1
        s=rnd.randrange(1,5)
        U=[[x]+[rnd.randrange(p) for _ in range(4)] for x in u]
        V=[[x]+[rnd.randrange(p) for _ in range(4)] for x in v]
        A=[r[:s]+[rnd.randrange(p) for _ in range(5-s)] for r in U]
        B=[r[:s]+[rnd.randrange(p) for _ in range(5-s)] for r in V]
        def mat(L,R,d):
            return [[sum(L[i][a]*R[j][d-a] for a in range(d+1))%p for j in range(w)] for i in range(w)]
        for d in range(s):assert mat(U,V,d)==mat(A,B,d)
        U1,V1=mat(U,V,s),mat(A,B,s)
        F=[[ (U1[i][j]-V1[i][j])%p for j in range(w)] for i in range(w)]
        assert all(F[i][j]==(u[i]*(V[j][s]-B[j][s])+(U[i][s]-A[i][s])*v[j])%p
                   for i,j in product(range(w),repeat=2))
        assert not any((F==[[ (a*int(i==j)+b*u[i]*v[j])%p for j in range(w)] for i in range(w)])
                       for a,b in product(range(1,p),range(p)))
        count+=1
        if any(c for row in F for c in row):killed+=1
    return dict(cases=count,nonzero_secants=killed)

result=dict(fixtures=[one(k) for k in (1,2,3,4,7,9,16,31,64)], tangent_controls=verify_tangents())
Path(__file__).with_name('MULTILANE-PRIVATE-BORDER-WIDTH3-SHARP-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))

