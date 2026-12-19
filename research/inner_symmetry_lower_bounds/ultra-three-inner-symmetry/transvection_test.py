#!/usr/bin/env python3
"""Exact finite-field transvection witnesses, polynomial tests, and scalar-extension split."""
from itertools import product
from collections import Counter
import json
class F:
    def __init__(self,p,f=None):
        self.p=p;self.f=f;self.d=(len(f)-1 if f else 1);self.q=p**self.d
        self.v=list(product(range(p),repeat=self.d))
        self.A=[[self.val([(u+w)%p for u,w in zip(self.coe(a),self.coe(b))]) for b in range(self.q)] for a in range(self.q)]
        self.M=[[self.rawmul(a,b) for b in range(self.q)] for a in range(self.q)]
        self.N=[self.val([(-u)%p for u in self.coe(a)]) for a in range(self.q)]
        assert all(self.pow(a,self.q-1)==1 for a in range(1,self.q))
    def val(self,v):return sum(u*self.p**i for i,u in enumerate(v))
    def coe(self,x):return [(x//self.p**i)%self.p for i in range(self.d)]
    def rawmul(self,a,b):
        if self.d==1:return a*b%self.p
        c=[0]*(2*self.d-1)
        for i,u in enumerate(self.coe(a)):
            for j,v in enumerate(self.coe(b)):c[i+j]+=u*v
        for k in range(2*self.d-2,self.d-1,-1):
            t=c[k];c[k]=0
            for i in range(self.d):c[k-self.d+i]-=t*self.f[i]
        return self.val([u%self.p for u in c[:self.d]])
    def s(self,*a):
        r=0
        for x in a:r=self.A[r][x]
        return r
    def m(self,*a):
        r=1
        for x in a:r=self.M[r][x]
        return r
    def pow(self,a,d):
        r=1
        for _ in range(d):r=self.M[r][a]
        return r
    def inv(self,x):assert x;return self.pow(x,self.q-2)
def conj(F,t,M):
    a,b,c,d=M
    return (F.s(a,F.m(t,c)),F.s(b,F.m(t,F.s(d,F.N[a])),F.N[F.m(t,t,c)]),c,F.s(d,F.N[F.m(t,c)]))
def prim(F,M):
    x=next(a for a in M if a)
    return tuple(F.m(u,F.inv(x)) for u in M)
def tests(F):
    q,p=F.q,F.p;vals=list(range(q));mom=[F.s(*(F.pow(t,k) for t in vals)) for k in range(3)]
    if q>=4:assert mom==[0,0,0]
    else:assert mom[q-1]==p-1
    polys=0
    for A in product(vals,repeat=4):
        a,b,c,d=A
        for t in vals:
            a0,b0,c0,d0=conj(F,t,A)
            assert F.s(a0,F.N[d0])==F.s(a,F.N[d],F.m(2%p,t,c))
            assert a0==F.s(a,F.m(t,c))
            assert F.s(a0,d0)==F.s(a,d)
            assert (conj(F,t,A)==A)==(t==0 or c==0 and a==d)
        polys+=1
    if p==2:
        if q<=4:
            M=(1,0,1,0);ws=[1 if q==2 else F.s(2,t,F.pow(t,2)) for t in vals]
        else:
            M=(0,0,1,0);ws=None
            for a,b in product(vals,repeat=2):
                z=[F.s(F.pow(t,q-2),a,F.m(b,t)) for t in vals]
                if all(z):ws=z;break
            assert ws is not None
        ts=[conj(F,t,M) for t in vals]
        weighted=[tuple(F.m(a,v) for v in m) for a,m in zip(ws,ts)]
    else:
        ws=[2 if t==0 else 1 for t in vals]
        ts=[conj(F,t,M) for M in ((1,0,0,0),(0,0,0,1)) for t in vals]
        weighted=[tuple(F.m(a,v) for v in m) for a,m in zip(ws+ws,ts)]
    assert all(any(M) for M in weighted)
    assert [F.s(*col) for col in zip(*weighted)]==[1,0,0,1]
    S=Counter(prim(F,x) for x in weighted);assert len(S)==len(weighted)
    for t in vals:assert Counter(prim(F,conj(F,t,x)) for x in weighted)==S
    return dict(q=q,characteristic=p,projective_products=len(weighted),weights=ws,action_checks=q,polynomial_matrices=polys,
                power_sums=mom,dot_coefficients=[1,0,0,1])
def split(F):
    p=F.p;f=F.f;z=p;w=F.pow(z,p);assert w!=z
    cols=[]
    for l in (z,w):
        v=(F.s(l,f[1]%p),1)
        for lead in (True,False):cols.append(v+(0,0) if lead else (0,0)+v)
    def mv(M,v):return tuple(F.s(*(F.m(x,y) for x,y in zip(row,v))) for row in M)
    checked=0
    for t in range(F.q):
        a,b=F.coe(t);u,v=F.coe(F.m(t,z))
        G=((1,0,a,u),(0,1,b,v),(0,0,1,0),(0,0,0,1))
        assert mv(G,cols[0])==cols[0] and mv(G,cols[2])==cols[2]
        s=F.pow(t,p)
        assert mv(G,cols[1])==tuple(F.s(x,F.m(t,y)) for x,y in zip(cols[1],cols[0]))
        assert mv(G,cols[3])==tuple(F.s(x,F.m(s,y)) for x,y in zip(cols[3],cols[2]))
        checked+=1
    return dict(base_prime=p,extended_q=F.q,embedded_dimension=4,checked=checked)
if __name__=='__main__':
    fields=[F(2),F(3),F(2,(1,1,1)),F(5),F(7),F(2,(1,1,0,1)),F(3,(1,0,1))]
    print(json.dumps(dict(dot=[tests(F) for F in fields],restriction_of_scalars=[split(fields[i]) for i in (2,6)]),indent=2))
