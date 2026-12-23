#!/usr/bin/env python3
"""Small, deterministic exact checks of the work/energy proof interfaces."""
from fractions import Fraction as F
from itertools import product
from math import ceil
import json
import random


def plus(U, V, p):
    return tuple((a+b)%p for a,b in zip(U,V))


def mul(U, V, p):
    a,b,c,d=U
    e,f,g,h=V
    return (a*e%p,(a*f+b*e)%p,(a*g+c*e)%p,(a*h+b*g+c*f+d*e)%p)


def inverse(V, p):
    a,b,c,d=V
    aa=pow(a,-1,p)
    return (aa, -aa**2*b%p, -aa**2*c%p, (2*aa**3*b*c-aa**2*d)%p)


def jets():
    rng=random.Random(274)
    checked=0
    for p in (2,3,5,7,11,101):
        for _ in range(600):
            U=tuple(rng.randrange(p) for j in range(4))
            V=(rng.randrange(1,p),)+tuple(rng.randrange(p) for j in range(3))
            a,b,c,d=U
            e,f,g,h=V
            ei=pow(e,-1,p)
            assert mul(V,inverse(V,p),p)==(1,0,0,0)
            q=mul(U,inverse(V,p),p)
            mixed=(ei*d-ei**2*a*h-ei**2*(b*g+c*f)+2*ei**3*a*f*g)%p
            assert q[3]==mixed
            assert mul(q,V,p)==U
            assert mul(U,V,p)[3]==(a*h+d*e+b*g+c*f)%p
            checked+=4
    return checked


def rref_kernel(M,p,t):
    a=[row.copy() for row in M]
    pivots=[]
    for j in range(t):
        k=next((k for k in range(len(pivots),len(a)) if a[k][j]),None)
        if k is None:
            continue
        i=len(pivots)
        a[i],a[k]=a[k],a[i]
        a[i]=[(x*pow(a[i][j],-1,p))%p for x in a[i]]
        for k,r in enumerate(a):
            if k!=i:
                a[k]=[(x-r[j]*y)%p for x,y in zip(r,a[i])]
        pivots.append(j)
    rows=[]
    for j in range(t):
        if j in pivots:
            continue
        X=[0]*t
        X[j]=1
        for i,k in enumerate(pivots):
            X[k]=(-a[i][j])%p
        rows.append(X)
    assert len(rows)>=t-len(M)
    return rows


def import_elimination():
    rng=random.Random(638)
    assertions=0
    for p in (2,3,5,13):
        for e,h,f in product((4,7,11),(0,1,3),(1,3,6)):
            inbound=[[rng.randrange(p) for _ in range(20)] for _ in range(h)]
            internal=[[rng.randrange(p) for _ in range(20)] for _ in range(f)]
            tau=[[rng.randrange(p) for _ in range(e)] for _ in range(h)]
            lam=[[rng.randrange(p) for _ in range(e)] for _ in range(f)]
            inside=[[sum(lam[s][i]*internal[s][j] for s in range(f))%p
                     for j in range(20)] for i in range(e)]
            Y=[[(inside[i][j]+sum(tau[s][i]*inbound[s][j] for s in range(h)))%p
                for j in range(20)] for i in range(e)]
            for row in rref_kernel(tau,p,e):
                assert all(sum(a*b for a,b in zip(row,t))%p==0 for t in tau)
                for j in range(20):
                    assert sum(row[i]*(Y[i][j]-inside[i][j]) for i in range(e))%p==0
                    assertions+=1
    return assertions


def mask_power_cover():
    checks=coeffs=0
    for mask in range(1,512):
        S=[(i,j) for i in range(3) for j in range(3) if (mask>>(3*i+j))&1]
        for k in (1,2):
            h=3**k
            support=S if k==1 else [(3*i+a,3*j+b) for (i,j),(a,b) in product(S,repeat=2)]
            assert len(support)==len(set(support))==len(S)**k
            orbit=[{((i+a)%h,(j+b)%h):(i,j) for i,j in support}
                    for a,b in product(range(h),repeat=2)]
            for i,j in product(range(h),repeat=2):
                assert sum((i,j) in X for X in orbit)==len(support)
            todo=set(product(range(h),repeat=2))
            assigned={}
            copies=0
            while todo:
                rep=max(range(len(orbit)),key=lambda l:len(todo&orbit[l].keys()))
                covered=todo&orbit[rep].keys()
                assert len(covered)*h*h>=len(todo)*len(support)
                for ix,jx in covered:
                    assigned[ix,jx]=(rep,orbit[rep][ix,jx])
                copies+=1
                todo-=covered
            # 1+log(9^k)<1+3k obtains an integer ledger for the cover bound.
            assert copies*len(support)<=h*h*(1+3*k)+len(support)
            # Check every retained output against its literal routed readers and
            # its contracted index after independent row and column relabeling.
            for (ix,jx),(rep,(i,j)) in assigned.items():
                a,b=divmod(rep,h)
                for c,d in product(range(2**k),repeat=2):
                    K={( (i+a)%h,c,d,(j+b)%h ):int(c==d)}
                    assert K.get((ix,c,d,jx),0)==int(c==d)
                    coeffs+=1
            checks+=1
    return checks,coeffs


def penalty(A,B,C):
    return max(F(0),C*(A+B)-A*B)**2/(4*A*B*C)


def exponents():
    ledgers=0
    vals=[F(i,8) for i in range(1,25)]
    for a,b,c in product(vals,repeat=3):
        if not a>=b>=c:
            continue
        f=penalty(a,b,c)
        assert f<=c/4
        assert (f==c/4)==(a==b==c)
        for k in (F(0),c/8,c/4,c/3,c/2,c):
            bound=max(F(0),c-2*k)**2/(4*c)
            assert penalty(c+2*k,c+2*k,c)==bound
            assert bound>=c/4-k
            ds=(c,c+k,c+2*k)
            assert all(penalty(i,j,c)>=bound for i,j in product(ds,repeat=2))
            ledgers+=1
    return ledgers


if __name__=="__main__":
    masks,coeffs=mask_power_cover()
    print(json.dumps({"powered_row_column_covers":masks,"literal_mask_coefficients":coeffs,
                      "mixed_division_positions":jets(),"incoming_source_elimination":import_elimination(),
                      "rational_slope_ledgers":exponents(),"status":"ok"},sort_keys=True))

