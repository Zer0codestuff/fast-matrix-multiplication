#!/usr/bin/env python3
"""Exhaustive rational parameter collision search for product-curve local surgery."""
from residual_pade_curves import *
from math import isqrt
import math
from collections import defaultdict,Counter
zero=[F(0)]
one=[F(1)]
def psub(A,B):
    C=A.copy()
    for i,x in enumerate(B):
        if i<len(C):C[i]-=x
        else:C.append(-x)
    return trim(C)
def divrem(A,B):
    assert B!=zero
    A=A.copy();R=[F(0)]*max(1,(len(A)-len(B)+1))
    while A!=zero and len(A)>=len(B):
        k=len(A)-len(B);r=A[-1]/B[-1];R[k]=r
        A=psub(A,[F(0)]*k+[r*w for w in B])
    return trim(R),A
def div(A,B):
    R,r=divrem(A,B)
    assert r==zero
    return R
def pgcd(A,B):
    while B!=zero:A,B=B,divrem(A,B)[1]
    if A==zero:return zero
    return [x/A[-1] for x in A]
def normalize_data(C):
    def combined(V):
        b=one
        for _,q in V:
            b=polyprod(b,div(q,pgcd(b,q)))
        A=[polyprod(a,div(b,q)) for a,q in V]
        g=zero
        for a in A:
            g=pgcd(g,a)
        assert g!=zero
        return [div(a,g) for a in A],g,b
    return [[combined(C[24*i+8*m:24*i+8*m+8]) for m in range(3)] for i in range(16)]
def rational_roots(A):
    if A==zero:return None
    roots=set()
    while len(A)>1 and not A[0]:roots.add(F(0));A=A[1:]
    if len(A)<2:return roots
    if len(A)==2:roots.add(-A[0]/A[1]);return roots
    d=lcm(*(x.denominator for x in A));Z=[int(d*x) for x in A];g=gcd(*Z);Z=[x//g for x in Z]
    def divisors(n):
        S=set();n=abs(n)
        for i in range(1,isqrt(n)+1):
            if n%i==0:S.update((i,n//i))
        return S
    for p,q in itertools.product(divisors(Z[0]),divisors(Z[-1])):
        for t in (F(p,q),F(-p,q)):
            if not peval(Z,t):roots.add(t)
    return roots
def prop(A,B):
    g=zero
    for i in range(8):
        for j in range(i):
            p=psub(polyprod(A[i],B[j]),polyprod(A[j],B[i]))
            g=pgcd(g,p)
            if g==one:return g
    return g
def ratlim(A,B,t):
    g=pgcd(A,B);A=div(A,g);B=div(B,g)
    if t is None:
        if len(A)>len(B):raise OverflowError
        if len(A)<len(B):return F(0)
        return A[-1]/B[-1]
    b=peval(B,t)
    if not b:raise OverflowError
    return peval(A,t)/b
def matrices_at(Z,t):
    Y=[]
    for row in Z:
        A=one;B=one
        for _,g,b in row:A=polyprod(A,g);B=polyprod(B,b)
        r=ratlim(A,B,t)/4
        try:T=[[peval(a,t) for a in h] if t is not None else [a[-1] if len(a)==max(map(len,h)) else F(0) for a in h] for h,_,_ in row]
        except ZeroDivisionError:raise OverflowError
        if t is None:
            v=sum(max(map(len,h))-1 for h,_,_ in row)
            if v:
                A=[F(0)]*v+A
                r=ratlim(A,B,None)/4
        Y.append((r,T))
    return Y
def primitive_factor(f):
    d=lcm(*(a.denominator for a in f));Z=[int(d*x) for x in f];g=gcd(*Z)
    assert g>0
    if next(a for a in Z if a)<0:g=-g
    return F(g,d),tuple(a//g for a in Z)
def cube_terms(Y):
    R=[]
    for w,T in Y:
        U=[]
        for f in T:
            x,b=primitive_factor(f);U.append(b);w*=x
        R.append((w,U))
    return R
def aggregate(T):
    out={}
    for w,row in T:add(out,prod(row),w)
    return out
def cap_metrics(T):
    caps=[]
    for m in range(3):
        W=defaultdict(list)
        for i,(w,row) in enumerate(T):
            if w:W[row[m]].append(i)
        for I in W.values():
            if len(I)<2:continue
            bad=[i for i in I if T[i][0].denominator!=1]
            for j in range(2,len(I)+1):
                for H in itertools.combinations(I,j):
                    Q=aggregate([T[i] for i in H]);
                    if any(v.denominator!=1 for v in Q.values()):continue
                    other=[u for u in range(3) if u!=m]
                    A=[[0]*8 for _ in range(8)]
                    for i,x in Q.items():
                        k=(i//64,(i//8)%8,i%8)
                        a,b=[k[u] for u in other];A[a][b]=x
                    caps.append((m,H,sum(T[i][0].denominator!=1 for i in H)))
    return caps
def main(name,path):
    D0,T,V=load(name)
    R=json.loads(path.read_text())
    C=[(list(map(F,a)),list(map(F,b))) for a,b in R['pade']]
    Z=normalize_data(C);poles=set().union(*(rational_roots(B) for _,B in C))
    collisions=defaultdict(list);always=[]
    for i,j in itertools.combinations(range(16),2):
        for m in range(3):
            g=prop(Z[i][m][0],Z[j][m][0])
            r=rational_roots(g)
            if r is None:always.append((i,j,m))
            elif r:
                for t in r:collisions[t].append((i,j,m))
    E=poles|set(collisions);cand=[]
    for t in sorted(E)+[None]:
        try:
            Y=cube_terms(matrices_at(Z,t))
        except OverflowError:
            cand.append((str(t),'nonfinite_product',len(collisions.get(t,())),[]));continue
        X=aggregate(Y);assert all(X.get(i,0)==v for i,v in enumerate(D0['residual']))
        caps=cap_metrics(Y)
        cand.append((str(t),sum(w.denominator!=1 for w,r in Y),len(collisions.get(t,())),caps))
    print(path.name,'rational poles',sorted(map(str,poles)),'rational collisions',sorted(map(str,collisions)),'identical pairs',always,flush=True)
    print(cand,flush=True)
    (path.with_name(path.stem+'_local_surgery.json')).write_text(json.dumps({'poles':sorted(map(str,poles)),'identical_pairs':always,'exceptional_points':cand},separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1],Path(sys.argv[2]))
