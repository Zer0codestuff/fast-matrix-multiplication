#!/usr/bin/env python3
"""Check the smooth four-parameter binary 3-leaf packet and non-gauge tangents."""
from itertools import product
import json,sys
from pathlib import Path
from quadratic import B,Span,cols,kernel,gaugebasis,carry,xorprod,atoms,bits
from carry48_rescue import read

class Field:
    def __init__(self,m,f):self.m=m;self.f=f
    def mul(self,a,b):
        c=0
        while b:
            if b&1:c^=a
            b>>=1;a<<=1
            if a>>self.m:a^=self.f
        return c
    def inv(self,x):
        assert x
        return next(y for y in range(1,1<<self.m)if self.mul(x,y)==1)
    def div(self,x,y):return self.mul(x,self.inv(y))
    def summ(self,it):
        z=0
        for x in it:z^=x
        return z

def verify_conic(F):
    M=F.mul;tested=0
    for x,y,s,h in product(range(1<<F.m),repeat=4):
        if not (1^x^y):continue
        lam=F.div(M(x,y),1^x^y)
        if not (1^M(lam,s)) or not(1^M(lam,h)):continue
        z=F.div(M(lam,1^s),1^M(lam,s));w=F.div(M(lam,1^h),1^M(lam,h))
        D=[tuple(M(a,b)for a in A for b in B)for A,B in [((1,x),(1,y)),((s,1),(1,z)),((1,w),(h,1))]]
        assert all(t[3]==M(lam,t[0]^t[1]^t[2])for t in D)
        J=[list(T[:3])+[a,b]for T,a,b in zip(zip(*D),(1,0,1),(0,1,1))]
        for i in range(3):
            which=next((k for k in range(i,3)if J[k][i]),None)
            if which is None:break
            J[i],J[which]=J[which],J[i];J[i]=[F.div(v,J[i][i])for v in J[i]]
            for k in range(3):
                if k!=i:J[k]=[u^M(J[k][i],v)for u,v in zip(J[k],J[i])]
        else:
            for j,goal in ((3,(1,0,1,0)),(4,(0,1,1,0))):
                assert tuple(F.summ(M(D[i][k],J[i][j])for i in range(3))for k in range(4))==goal
            tested+=1
    return tested

def main():
    F=B/'carry48-anneal-88431.txt';T=read(F);J=cols(T);P,K=kernel(J);S=Span()
    gg=[v for v in gaugebasis(T)if S.put(v)];assert len(gg)==141
    a0,b0,c0=T[47];a1,bb,cc=T[9];aa,b1,c1=T[39]
    assert (aa,bb,cc)==(a0,b0,c0^c1) and a0 not in (0,a1) and b0 not in (0,b1)and c0 not in (0,c1)
    def tang(t,m,v,s,n,w):return (v<<(48*t+16*m))^(w<<(48*s+16*n))
    Z=[tang(47,0,a1,9,2,c0),tang(47,1,b1,39,2,c0),tang(9,0,a0,47,2,c0^c1),tang(39,1,b0,47,2,c1)]
    for z in Z: assert xorprod(z,J)==0 and S.put(z)
    assert len(S.p)==len(K)==145
    W=Span();[W.put(v)for v,x in P.values()];c=carry(T);w=W.dual(c)
    assert (w&c).bit_count()%2==1 and all((v&w).bit_count()%2==0 for v in J)
    A=[T[i]for i in (9,39,47)];D=[(a0^a1,b0,c0^c1),(a0,b0^b1,c1)]
    z=0
    for u in A+D:z^=atoms(*u)
    assert not z
    out={'seed':F.name,'jacobian_rank':len(P),'gauge_rank':len(gg),'packet_tangent_rank':4,'full_tangent_rank':len(K),'packet_terms':[9,39,47],'packet_binary_rank':2,'carry_dual':list(bits(w)),'extension_replays':{str(1<<m):verify_conic(Field(m,f))for m,f in [(1,3),(2,7),(3,11),(4,19)]}}
    print(json.dumps(out,indent=2,sort_keys=True))
if __name__=='__main__':main()
