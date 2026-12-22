#!/usr/bin/env python3
"""Check sparse commutator/skew maps on exact graph decompositions.
Diagonal operations never multiply two data vectors. Includes GF(8)."""
from itertools import product,combinations
from random import Random
from pathlib import Path
import json

class Field:
    def __init__(self,p):self.p=p
    def add(self,a,b):return a^b if self.p==8 else (a+b)%self.p
    def neg(self,a):return a if self.p==8 else -a%self.p
    def mul(self,a,b):
        if self.p!=8:return a*b%self.p
        c=0
        while b:
            if b&1:c^=a
            a<<=1
            if a&8:a^=11
            b>>=1
        return c
    def inv(self,x):return next(i for i in range(1,self.p) if self.mul(x,i)==1)
    def sum(self,V):
        x=0
        for y in V:x=self.add(x,y)
        return x
    def pow(self,x,n):
        s=1
        for _ in range(n):s=self.mul(s,x)
        return s
    def scale(self,s,x):return tuple(self.mul(s,a) for a in x)
    def vp(self,x,y):return tuple(self.add(a,b) for a,b in zip(x,y))
    def dot(self,x,y):return self.sum(self.mul(a,b) for a,b in zip(x,y))
    def basis(self,L):
        basis={}
        for u in L:
            v=self.reduce(u,basis)
            i=next((i for i,x in enumerate(v) if x),None)
            if i is not None:basis[i]=self.scale(self.inv(v[i]),v)
        return basis
    def reduce(self,v,B):
        v=list(v)
        for i,b in sorted(B.items()):
            if v[i]:
                z=self.neg(v[i])
                for j in range(i,len(v)):
                    if b[j]:v[j]=self.add(v[j],self.mul(z,b[j]))
        return tuple(v)

def replay(n,m,w,d,Aedges,p,selected=None):
    f=Field(p);r=Random(n+5*m+7*w+13*d+p)
    E=len(Aedges); q=w-1
    counts={}
    edges=sorted(Aedges)
    assert all(any(a==i for a,b in edges) for i in range(n))
    if selected is None:selected=list(range(m))
    assert all(sum(b==j for a,b in edges)>=d+1 for j in selected)
    sd={(i,j):k for k,(i,j) in enumerate(edges)}
    products=[(tuple([int(h==i*w+s) for h in range(n*w)]),
               tuple([int(h==j*w+s) for h in range(m*w)]),
               tuple([int(h==sd[i,j]) for h in range(E)]))
              for (i,j),s in product(edges,range(w))]
    # Add dependent cancelling pair terms to exercise non-native anchors.
    # Their sums are literally zero; native terms certify exact full tensor.
    for _ in range(4):
        a,b,c=(tuple(r.randrange(p) for _ in range(l)) for l in (n*w,m*w,E))
        assert any(a) and any(b)
        products.extend(((a,b,c),(a,b,f.scale(f.neg(1),c))))
    R=len(products)
    zfun=lambda b:tuple(f.dot(y,b) for x,y,z in products)
    wfun=lambda v:tuple(f.sum(f.mul(products[i][2][j],a) for i,a in enumerate(v))
                        for j in range(E))
    dh=lambda a:tuple(f.dot(x,a) for x,y,z in products)
    dm=lambda a,b:tuple(f.mul(x,y) for x,y in zip(a,b))
    # Pick a common lane gauge in which D0 is invertible. Store the rows
    # in physical coordinates rather than conjugating the decomposition.
    for _ in range(2500):
        u0=tuple(r.randrange(1,p) for j in range(n))
        p0=tuple(r.randrange(1,p) for s in range(w))
        D0=dh(tuple(f.mul(x,y) for x in u0 for y in p0))
        if all(D0):break
    else: raise Exception("no test normalization")
    # p_s standard coordinates s>0 (p0[0]!=0), so B has dual
    # lane e_0/p0[0] and e_s-(p0[s]/p0[0])e_0, respectively.
    p_basis=[p0]+[tuple(int(s==i) for s in range(w)) for i in range(1,w)]
    q_basis=[tuple([f.inv(p0[0])]+[0]*q)]+[
        tuple([f.mul(f.neg(p0[s]),f.inv(p0[0]))]+[int(i==s) for i in range(1,w)])
        for s in range(1,w)]
    assert all(f.dot(x,y)==int(i==j) for (i,x),(j,y) in product(enumerate(p_basis),enumerate(q_basis)))
    vander=[tuple(f.mul(u0[row],f.pow(row,i)) for row in range(n)) for i in range(d+1)]
    for j in selected:
        assert len(f.basis([tuple(a[i] for i,b in edges if b==j) for a in vander]))==d+1
    D=[dh(tuple(f.mul(x,y) for x in a for y in p_basis[0])) for a in vander]
    Ds=[dh(tuple(f.mul(x,y) for x in u0 for y in ps)) for ps in p_basis[1:]]
    Bvar=lambda j,s:tuple(q_basis[s][t] if col==j else 0
                          for col,t in product(range(m),range(w)))
    U=list(product(range(m),range(1,w)))
    S=list(product(selected,range(1,w)))
    zU={key:zfun(Bvar(*key)) for key in U}
    z0={j:zfun(Bvar(j,0)) for j in range(m)}
    J=f.basis([dm(D0,zU[key]) for key in U])
    assert len(J)==len(U)
    zero=(0,)*R
    assert all(not any(wfun(x)) for x in J.values())
    Fips={}
    Gips={}
    for i in range(d):
        for key in S:
            v=dm(D[i+1],zU[key])
            assert not any(wfun(v))
            Fips[i,key]=f.reduce(v,J)
    commutators=0
    for s in range(q):
        for key in S:
            j,s0=key
            g=f.vp(dm(Ds[s],zU[key]),f.scale(f.neg(1),dm(D0,z0[j]) if s+1==s0 else zero))
            assert not any(wfun(g))
            Gips[s,key]=f.reduce(g,J)
            for i in range(d):
                full_f=dm(D[i+1],zU[key])
                left=f.vp(dm(Ds[s],full_f),f.scale(f.neg(1),dm(D[i+1],g)))
                right=dm(D0,dm(D[i+1],z0[j])) if s+1==s0 else zero
                assert left==right
                commutators+=1
    la=len(f.basis(Fips.values()))
    H=[]
    for i,j in combinations(range(d),2):
        for key in S:
            yh=[zero]*d
            yh[i]=Fips[j,key]
            yh[j]=f.scale(f.neg(1),Fips[i,key])
            H.append(sum(yh,()))
    ha=len(f.basis(H))
    assert 2*ha>=(d-1)*la
    ph=[]
    for s,h in product(range(q),H):
        ph.append(zero+zero*(s*d)+h+zero*((q-s-1)*d))
    for i in range(d):
        for key in S:
            U0=[zero]*(q*d)
            for s in range(q):
                U0[s*d+i]=f.scale(f.neg(1),Gips[s,key])
            ph.append(Fips[i,key]+sum(U0,()))
    phirank=len(f.basis(ph))
    assert phirank==d*len(S)+q*ha
    assert phirank<=la+q*d*(R-E-len(U))
    return {"field_order":p,"shape":[n,m],"adjacencies":E,"width":w,"vander_extra":d,
            "columns_selected":selected,"product_terms":R,"J_rank":len(J),
            "L_rank":la,"H_rank":ha,"Phi_rank":phirank,"commutator_checks":commutators}

def affine(p):
    P=list(product(range(p),repeat=2))
    E={(i,j) for i,(a,b) in enumerate(P) for j,(x,y) in enumerate(P) if y==(a*x+b)%p}
    return p*p,p*p,E
n,m,E=affine(3)
a=replay(n,m,2,2,E,11)
b=replay(6,5,2,4,{(i,j) for i,j in product(range(6),range(5)) if i!=j},8)
c=replay(6,5,3,3,{(i,j) for i,j in product(range(6),range(5)) if i!=j and (i+1)%6!=j},7)
d=replay(6,6,2,3,{(i,j) for i,j in product(range(6),range(6)) if j<4 or i==j},11,selected=list(range(4)))
out={"controls":[a,b,c,d]}
Path(__file__).with_name("RR-GRAPH-SKEW-LOWER-REPLAY.json").write_text(json.dumps(out,indent=2)+"\n")
print(json.dumps(out,indent=2))
