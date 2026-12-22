#!/usr/bin/env python3
"""Independent linear algebra for Ext tests from U^2 into P_Z at a positive ruler jet."""
from itertools import product
import argparse
from fractions import Fraction

def normalize(a,p):
    return [x%p for x in a] if p else list(map(Fraction,a))
def unit(i):
    return [int(j==i) for j in range(12)]
def add(v,w):
    return [x+y for x,y in zip(v,w)]
def shift(v,k):
    return [0 if j%4<k else v[j-k] for j in range(12)]
def scale(v,c):
    return [x*c for x in v]
def addmat(v,w):
    return [add(a,b) for a,b in zip(v,w)]
def reduce(a,basis,p):
    a=normalize(a,p)
    for i,b in basis:
        a=normalize([x-a[i]*y for x,y in zip(a,b)],p)
    return a
def extend(a,basis,p):
    v=reduce(a,basis,p)
    if not any(v):return False
    i=next(i for i,x in enumerate(v) if x)
    u=pow(v[i],-1,p) if p else 1/v[i]
    basis.append((i,normalize(scale(v,u),p)))
    return True
def space(V,p):
    basis=[]
    for v in V:extend(v,basis,p)
    return basis
def complement(basis,p):
    n=len(basis)
    c=basis[:]
    for i in range(12):extend(unit(i),c,p)
    return [v for i,v in c[n:]]
def prea(a,w):
    # w=(w_bc,w_bd,w_cd)
    s,t,u=[w[4*i:4*i+4] for i in range(3)]
    def f(*q):
        return [v for z in q for v in z]
    def ss(x):return [0]+x[:3]
    def neg(x):return [-v for v in x]
    O=[0]*4
    return (f(O,neg(ss(s)),neg(ss(t))), f(O,s,t), f(neg(s),O,u), f(neg(t),neg(u),O))[a]

def solve(mat,p,n=None):
    if n is None:n=len(mat[0])
    B=space(mat,p)
    piv=sorted(i for i,b in B)
    N=[]
    for i in range(n):
        if i in piv:continue
        v=[int(i==j) for j in range(n)]
        for j,b in reversed(B):v[j]=normalize([-sum(x*y for x,y in zip(v,b))],p)[0]
        N.append(v)
    return N
def lin(v,list_):
    return [sum(t*b for t,b in zip(v,row)) for row in zip(*list_)]
def main(p):
    u0=add(scale(unit(1),-1),unit(4)); u1=shift(u0,1)
    U=space([u0,u1],p); UC=complement(U,p)
    Q=space([unit(i) for i in range(3)]+[add(scale(unit(i+5),-1),unit(i+8)) for i in range(3)],p)
    z=[0]*12
    SRC=[(w,z) for w in UC]+[(z,w) for w in UC]
    q=lambda a,w:reduce(prea(a,w),Q,p)
    NATIVE=[reduce(add(prea(0,w),prea(1,v)),Q,p)+reduce(add(prea(2,w),prea(3,v)),Q,p) for w,v in SRC]
    NK=solve(list(zip(*NATIVE)),p)
    all_eval=[]
    for n in NK:
        w=lin(n,[v[0] for v in SRC]);v=lin(n,[v[1] for v in SRC])
        ar=[q(i,t) for t in (w,v) for i in range(4)]
        print('p',p,'source_N_kernel',len(NK),'w',w,'v',v,'precomp_rank',len(space(ar,p)))
        all_eval.append(ar)
    assert len(NK)==9
    for v in NK:
        assert all(x==0 for x in normalize(lin(v,NATIVE),p))
    ww=unit(7)
    witness=[q(i,ww) for i in range(4)]
    assert not any(witness[0]) and not any(witness[2])
    assert len(space(witness,p))==2 and any(reduce(ww,U,p))
    print('PASS explicit w=(0,x^3,0),v=0; rank 2, native zero')
if __name__=='__main__':
    for p in (0,2,3,7,101):main(p)
