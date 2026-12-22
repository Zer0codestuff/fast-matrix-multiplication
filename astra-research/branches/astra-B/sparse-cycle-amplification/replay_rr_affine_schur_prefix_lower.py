#!/usr/bin/env python3
"""Independent finite tests of prefix-skew, multipilot tangent, lane tests."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import json

class Field:
    def __init__(self,q):self.q=q
    def add(self,a,b):return a^b if self.q==4 else (a+b)%self.q
    def neg(self,a):return a if self.q==4 else -a%self.q
    def mul(self,a,b):
        if self.q!=4:return a*b%self.q
        z=0
        while b:
            if b&1:z^=a
            a<<=1
            if a&4:a^=7
            b>>=1
        return z
    def sum(self,L):
        z=0
        for x in L:z=self.add(z,x)
        return z
    def scale(self,s,x):return tuple(self.mul(s,a) for a in x)
    def dot(self,a,b):return self.sum(self.mul(x,y) for x,y in zip(a,b))
    def inv(self,x):return next(i for i in range(1,self.q) if self.mul(i,x)==1)
    def reduce(self,v,B):
        v=list(v)
        for i,b in sorted(B.items()):
            if v[i]:
                z=self.neg(v[i])
                for j in range(i,len(v)):
                    if b[j]:v[j]=self.add(v[j],self.mul(z,b[j]))
        return tuple(v)
    def rref(self,L):
        B={}
        for u in L:
            v=self.reduce(u,B)
            i=next((i for i,x in enumerate(v) if x),None)
            if i is not None:B[i]=self.scale(self.inv(v[i]),v)
        for i in sorted(B,reverse=True):
            for j in sorted(k for k in B if k<i):
                if B[j][i]:
                    v=self.scale(self.neg(B[j][i]),B[i])
                    B[j]=tuple(self.add(a,b) for a,b in zip(B[j],v))
        return B
    def null(self,L,n):
        B=self.rref(L)
        return [tuple((int(i==j) if i not in B else self.neg(B[i][j]))
                      for i in range(n)) for j in range(n) if j not in B]

def pilot_fixture(q):
    f=Field(q);rng=Random(95691+q)
    n,m,d=8,12,4
    fam=[tuple(tuple(rng.randrange(q) if i<end else 0 for i in range(m))
               for j in range(n)) for end in (3,7,9,12)]
    def linear(C):
        return tuple(tuple(f.sum(f.mul(x,F[j][i]) for x,F in zip(C,fam))
                           for i in range(m)) for j in range(n))
    family=[linear(c) for c in product(range(q),repeat=d)]
    pilots=[]; r=[0];old={}; tests=0
    for _ in range(d):
        rank=max(len(f.rref([f.reduce(v,old) for v in x])) for x in family)
        T=next(x for x in family if len(f.rref([f.reduce(v,old) for v in x]))==rank)
        new=f.rref(list(old.values())+list(T))
        assert len(new)-len(old)==rank
        tx=[f.reduce(v,old) for v in T]
        P=f.null(zip(*tx),n)
        assert len(P)==n-rank
        for L in family:
            for z in P:
                y=tuple(f.dot(z,c) for c in zip(*L))
                assert not any(f.reduce(y,new))
                tests+=1
        pilots.append(T); r.append(len(new));old=new
    increments=[b-a for a,b in zip(r,r[1:])]
    assert all(a>=b for a,b in zip(increments,increments[1:]))
    H=[];zero=(0,)*m
    for i,j in combinations(range(d),2):
        for k in range(n):
            col=[zero]*d
            col[i]=pilots[j][k]
            col[j]=f.scale(f.neg(1),pilots[i][k])
            H.append(sum(col,()))
    rankH=len(f.rref(H))
    prefix=[sum((d-i-1)*x for i,x in enumerate(increments[:j])) for j in range(1,d+1)]
    assert all(rankH>=x for x in prefix)
    return {"field_order":q,"pilot_family":len(family),"image_ranks":r,
            "increments":increments,"tangent_product_memberships":tests,
            "skew_rank":rankH,"prefix_skew_lower_bounds":prefix}

def lane_fixture(q,w):
    f=Field(q)
    basis=[tuple(int(i==j) for i in range(w)) for j in range(w)]
    def test(last):
        rows=[]
        for p in basis+[last]:
            for z in f.null([p],w):
                rows.append(tuple(f.mul(x,y) for x,y in product(p,z)))
        return w*w-len(f.rref(rows))
    assert test((1,)*w)==1
    assert test((1,)*(w-1)+(0,))==2
    return {"field_order":q,"width":w,"general_position_solution_dim":1,
            "one_zero_last_coordinate_mutant_dim":2}

out={"prefix_controls":[pilot_fixture(p) for p in (3,4,5)],
     "lane_controls":[lane_fixture(p,w) for p,w in ((3,2),(4,3),(5,4),(4,5))]}
Path(__file__).with_name("RR-AFFINE-SCHUR-PREFIX-LOWER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
