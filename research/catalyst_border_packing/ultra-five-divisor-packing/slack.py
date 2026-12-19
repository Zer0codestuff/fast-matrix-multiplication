#!/usr/bin/env python3
"""Check geometrically protected matrix units under two small compressions."""
from random import Random
from itertools import product
import json


def rr(rows,n,p):
    A=[list(v)for v in rows];h=0;piv=[]
    for j in range(n):
        k=next((k for k in range(h,len(A))if A[k][j]%p),None)
        if k is None:continue
        A[h],A[k]=A[k],A[h];u=pow(A[h][j],-1,p)
        A[h]=[x*u%p for x in A[h]]
        for k in range(len(A)):
            if k!=h and A[k][j]:
                f=A[k][j];A[k]=[(x-f*y)%p for x,y in zip(A[k],A[h])]
        h+=1;piv.append(j)
    return A[:h],piv


def null(rows,n,p):
    A,piv=rr(rows,n,p);out=[]
    for f in set(range(n))-set(piv):
        z=[0]*n;z[f]=1
        for a,b in zip(A,piv):z[b]=(-a[f])%p
        out.append(z)
    return out


def inv(A,p):
    n=len(A);Q=[r+[int(i==j) for j in range(n)]for i,r in enumerate(A)]
    L,I=rr(Q,2*n,p);assert I==list(range(n));return [r[n:]for r in L]


def case(a,b,c,delta,kap,p,seed):
    rng=Random(seed);domain=[[rng.randrange(p) for _ in range(a)]for _ in range(delta*b)]
    F=[[rng.randrange(p)for _ in range(a)]for _ in range(kap*c)]
    Fb,pivs=rr(F,a,p)
    W=[];joint=list(Fb);h=max(0,a-b*delta-c*kap)
    for w in null(domain,a,p):
        if len(W)==h:break
        if len(rr(joint+[w],a,p)[1])>len(joint):joint.append(w);W.append(w)
    assert len(W)==h
    for i in range(a):
        e=[int(j==i)for j in range(a)]
        if len(rr(joint+[e],a,p)[1])>len(joint):joint.append(e)
    X=inv(joint,p)
    dual=[[row[len(Fb)+i]for row in X]for i in range(h)]
    dot=lambda x,y:sum(s*t for s,t in zip(x,y))%p
    assert all(not dot(w,d) for w in W for d in domain)
    assert all(not dot(f,l) for l in dual for f in F)
    assert all(dot(l,w)==int(i==j)for i,l in enumerate(dual)for j,w in enumerate(W))
    # e_ij(w)=W_i*l_j(w) are literal matrix units preserving the
    # kept domain, killing the quotient kernel, with full image on W.
    return h*h


def run():
    units=cases=0
    for a,b,c,d,k in [(13,2,3,1,1),(16,2,2,2,1),(9,2,3,0,1),(9,3,2,1,0),
                     (6,2,3,1,1),(3,2,2,1,1)]:
        for p in (2,3,7):
            for seed in range(3):units+=case(a,b,c,d,k,p,seed);cases+=1
    # Source MM(99,7,7), two complementary target aspects. All
    # ordinary dimensions pass and both outside modes have slack 7.
    a=99;b=c=7;u=49
    du=a*b-u*(2+12);dv=a*c-u*(12+2)
    assert (du,dv)==(7,7) and b*c>=2*2*12
    h=a-b*du-c*dv
    assert h==1 and not any(2*x+12*y==7 and 12*x+2*y==7 for x,y in product(range(8),repeat=2))
    return dict(random_geometry_checks=cases,protected_matrix_units=units,
                nonzero_slack_example=dict(source=[a,b,c],targets=[[u,2,12],[u,12,2]],
                    domain_slack=du,range_slack=dv,protected_multiplicity=h))
if __name__=="__main__":
    print(json.dumps(run(),indent=2,sort_keys=True))
