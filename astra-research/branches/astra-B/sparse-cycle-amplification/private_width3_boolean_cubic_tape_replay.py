#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json, random
root=Path(__file__).parent
rng=random.Random(434262)
def build(n,k):
    s=[1<<i for i in range(n)]
    P=[sum(1<<j for j in c) for d in (2,3) for c in combinations(range(n),d)][:k]
    S=s+P
    A=[];B=[];W=[]; al=[]
    for T in P:
        keys=[i for i in range(n) if (T>>i)&1]
        A.append([]); B.append([]);al.append([])
        for U in S:
            val=[(U>>i)&1 for i in keys]
            if len(keys)==2:
                f,g=val; h=f*g
            else:
                x,y,z=val;f,g=x-y,x-z
                h=x-x*y-x*z-y*z+2*x*y*z
            assert h==(f if f==g else 0)
            D=(h-f,h-g,h)
            ix=[j for j,v in enumerate(D) if v]
            assert len(ix)<=1 and (not ix or abs(D[ix[0]])==1)
            A[-1].append(D)
            B[-1].append(tuple(int(bool(ix) and i==ix[0]) for i in range(3)))
            al[-1].append(h)
        # First take inclusion differences, then solve the transpose
        # of the graded monomial transform (pairs receive triple corrections).
    mobius=lambda T,U: (-1)**((T^U).bit_count()) if T&U==U else 0
    triples=[T for T in P if T.bit_count()==3]
    for T in P:
        if T.bit_count()==3:
            W.append([F(mobius(T,U),2) for U in S])
        else:
            assert T.bit_count()==2
            W.append([F(mobius(T,U))+sum(F(mobius(V,U),2) for V in triples if V&T==T) for U in S])
    return S,P,A,B,W,al
def check(n,k):
    S,P,A,B,W,al=build(n,k)
    good=0
    for i,T in enumerate(P):
        for h,U in enumerate(P):
            assert sum(a*b for a,b in zip(W[i],al[h]))==(i==h)
            for u in range(3):
                for v in range(3):
                    assert sum(W[i][t]*A[h][t][u]*B[h][t][v] for t,V in enumerate(S))==(i==h and u==v)
                    good+=1
        for bit in range(n):
            assert sum(W[i][j]*((V>>bit)&1) for j,V in enumerate(S))==0
    return good
def ordered(n,k,mod,loops):
    S,P,A,B,W,al=build(n,k)
    add=lambda X,Y:tuple((a+b)%mod for a,b in zip(X,Y))
    sub=lambda X,Y:tuple((a-b)%mod for a,b in zip(X,Y))
    def agg(v):
        r=(0,)*4
        for x in v:r=add(r,x)
        return r
    def sc(a,X):
        a=F(a)
        a=a.numerator*pow(a.denominator,-1,mod)%mod
        return tuple(a*b%mod for b in X)
    def mm(A,B):
        return tuple((A[2*i]*B[j]+A[2*i+1]*B[2+j])%mod for i in range(2) for j in range(2))
    uses=badrev=0
    for _ in range(loops):
        X=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(3)] for j in range(k)]
        Y=[[tuple(rng.randrange(mod) for _ in range(4)) for i in range(3)] for j in range(k)]
        bank={}
        C=[];C_bad=[]
        for t,V in enumerate(S):
            La=[(h,i,A[h][t][i]) for h in range(k) for i in range(3) if A[h][t][i]]
            Lb=[(h,i) for h,i,_ in La]
            pa=agg(sc(c,X[h][i]) for h,i,c in La)
            pb=agg(Y[h][i] for h,i in Lb)
            val=mm(pa,pb);bad=val
            for h,i,c in La:
                for q,j in Lb:
                    if h==q:continue
                    key=(h,i,q,j)
                    if key not in bank:bank[key]=mm(X[h][i],Y[q][j])
                    val=sub(val,sc(c,bank[key]))
                    bad=sub(bad,sc(c,mm(Y[q][j],X[h][i])))
                    uses+=1
            C.append(val);C_bad.append(bad)
        for h in range(k):
            want=agg(mm(X[h][i],Y[h][i]) for i in range(3))
            have=agg(sc(w,c) for w,c in zip(W[h],C) if w)
            bad=agg(sc(w,c) for w,c in zip(W[h],C_bad) if w)
            assert have==want
            badrev+=bad!=want
    return dict(n=n,k=k,r=len(S),modulus=mod,outputs=k*loops,crossing_uses=uses,reversed_crossing_failures=badrev)
profiles=[(2,1),(3,2),(3,4),(4,7),(4,10),(5,9),(5,20),(6,26),(6,35),(7,56)]
exact=[dict(n=n,k=k,coefficients=check(n,k)) for n,k in profiles]
ring=[ordered(*t) for t in ((4,10,9,3),(5,20,25,3),(5,12,15,3),(6,15,10,3),(5,10,8,3),(5,14,7,3))]
assert all(r["reversed_crossing_failures"] for r in ring)
out=dict(exact=exact,ordered=ring)
(root/"MULTILANE-PRIVATE-WIDTH3-BOOLEAN-CUBIC-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print("PASS",sum(r["coefficients"] for r in exact),sum(r["outputs"] for r in ring),sum(r["crossing_uses"] for r in ring))
