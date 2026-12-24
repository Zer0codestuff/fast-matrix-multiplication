#!/usr/bin/env python3
from fractions import Fraction as F
import itertools as I
from random import Random
import json
rng=Random(892416)
L={'gauge_hessian_entries':0,'rank_two_witnesses':0,'two_parameter_power_coefficients':0,'homogeneous_test_signs':0}
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sc(A,c):return [[c*x for x in u] for u in A]
def outer(u,v):return [[a*b for b in v] for a in u]
def rank(A):
    A=[list(map(F,row)) for row in A];q=0
    for j in range(len(A[0])):
        i=next((i for i in range(q,len(A)) if A[i][j]),None)
        if i is None:continue
        A[q],A[i]=A[i],A[q];p=A[q][j];A[q]=[x/p for x in A[q]]
        for k in range(q+1,len(A)):
            p=A[k][j];A[k]=[x-p*y for x,y in zip(A[k],A[q])]
        q+=1
        if q==len(A):break
    return q
# Coefficients in the two-variable truncated nilpotent ring x²=y²=0.
def m(i,x):return tuple(F(x) if i==j else F(0) for j in range(4))
def plus(a,b):return tuple(x+y for x,y in zip(a,b))
def times(a,b):
    v=[F(0)]*4
    for i,j in I.product(range(4),repeat=2):
        if not i&j:v[i|j]+=a[i]*b[j]
    return tuple(v)
def inv(a):
    s=[1/a[0]]+[F(0)]*3
    for k in range(1,4):s[k]=-sum(a[i]*s[k^i] for i in range(1,4) if i&k==i)/a[0]
    return tuple(s)
def power(a,k):
    if k<0:a=inv(a);k=-k
    out=m(0,1)
    for _ in range(k):out=times(out,a)
    return out
def jet(g,d,H,i,j):return (g,d[i],d[j],H[i][j])
def vec(n):return [F(rng.randrange(-4,5)) for _ in range(n)]
def sym(n):
    A=[vec(n) for _ in range(n)]
    return [[A[i][j]+A[j][i] for j in range(n)] for i in range(n)]
for n in range(2,9):
    for _ in range(50):
        g=F(rng.randrange(1,7));dg=vec(n);Hg=sym(n)
        total=[[F(0)]*n for _ in range(n)]
        fixed=[[F(0)]*n for _ in range(n)]
        for a in (-4,-1,0,1,3):
            h=F(rng.randrange(-4,5));dh=vec(n);Hh=sym(n);weight=F(rng.randrange(-4,5))
            for i,j in I.product(range(n),repeat=2):
                v=times(power(jet(g,dg,Hg,i,j),a),jet(h,dh,Hh,i,j))[3]
                want=g**a*Hh[i][j]+a*g**(a-1)*h*Hg[i][j]+a*g**(a-1)*(dg[i]*dh[j]+dh[i]*dg[j])+a*(a-1)*g**(a-2)*h*dg[i]*dg[j]
                assert v==want;total[i][j]+=weight*v
                fixed[i][j]+=weight*(g**a*Hh[i][j]+a*g**(a-1)*h*Hg[i][j])
                L['gauge_hessian_entries']+=1
            d=1-a
            for rho in [F(1,9),F(2),F(13,5)]:
                assert (rho*g)**a*rho**d*h==rho*g**a*h
                L['homogeneous_test_signs']+=1
        diff=add(total,sc(fixed,-1))
        assert rank(diff)<=2
        L['rank_two_witnesses']+=1
# Exact two-variable coefficient extraction in tensor powers, including
# nonzero t-order terms that must not contribute to the nested coefficient.
def pm(A,B):
    C={}
    for (i,j),a in A.items():
        for (u,v),b in B.items():C[i+u,j+v]=C.get((i+u,j+v),F(0))+a*b
    return C
for d in range(1,7):
    for _ in range(18):
        fs=[]
        for j in range(d):
            b=2; p={(0,b):F(rng.randrange(1,8)),(0,b+1):F(rng.randrange(-4,5)),(1,0):F(rng.randrange(-4,5)),(2,1):F(rng.randrange(-4,5))}
            fs.append(p)
        out={(0,0):F(1)}
        expected=F(1)
        for p in fs:out=pm(out,p);expected*=p[(0,2)]
        assert out[(0,2*d)]==expected
        assert all(not x for (i,j),x in out.items() if i==0 and j<2*d)
        L['two_parameter_power_coefficients']+=1
print(json.dumps(L,sort_keys=True,indent=2))
