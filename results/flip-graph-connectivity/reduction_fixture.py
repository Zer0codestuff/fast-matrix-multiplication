#!/usr/bin/env python3
"""Exact reduction trigger fixture for two-product ordinary flip search."""
from collections import Counter
from itertools import combinations, product
import hashlib
import json
from two_flip_fixture import NCL, add, expand, ordinary_ballast, verify_full

class Probe:
    def __init__(self,H,e,k):
        assert k//2==e
        self.H=H;self.e=e;self.k=k;self.l=4*e+1-k
        a,b,c=H.shape
        self.aJ,self.aP,self.ab,self.p=range(a,a+4)
        self.bJ,self.bP,self.b=range(b,b+3)
        self.cU,self.cX,self.cP=range(c,c+3)
        self.exshape=(a+4,b+3,c+3)
        self.shape=(a+7,b+6,c+7)
        self.R=H.R
        self.j,self.jp,self.um,self.xm,self.xp=range(3*H.R,3*H.R+5)
        self.base=dict(H.base)
        v={(self.aJ,self.bJ,0):1,(self.aP,self.bP,0):1,
           (self.ab,k,0):1,(self.ab,self.bJ,0):-1,
           (self.aJ,self.b,0):1,(self.aP,self.b,0):1,(self.ab,self.b,0):-1,
           (self.aJ,H.R+e,self.cU):1,(self.p,self.bJ,self.cX):1,(self.p,self.bP,self.cP):1}
        v.update({(self.ab,i,0):z for i,z in H.test[k].items()})
        assert not (self.base.keys() & v.keys())
        self.base.update(v)
        self.triggerA={self.aJ:1,self.ab:-1,self.p:1}
        self.triggerB={self.bJ:1,self.b:1}

    def make(self,u,w,x=0):
        H=self.H;D=H.make(u,w); z=u[self.k]
        assert x in (0,1) and x*z==0
        a,b,c=D[self.k];D[self.k]=({**a,self.ab:1},b,c)
        A={self.aJ:1,self.ab:-1};B={self.bJ:1,self.b:1}
        C={self.aP:1};E={self.bP:1,self.b:1}
        MC={self.cU:1};MX={self.cX:1};MP={self.cP:1}
        if z:B[H.R+self.e]=z;MC[0]=-z
        if x:A[self.p]=x;C[self.p]=-x;MX[0]=-x;MP[0]=x
        D.extend([(A,B,{0:1}),(C,E,{0:1}),({self.aJ:1},{H.R+self.e:1},MC),
                  ({self.p:1},{self.bJ:1},MX),({self.p:1},{self.bP:1},MP)])
        return D

    def null(self):
        R=self.exshape
        D=[]
        for x in range(1,16):
            a=dict(self.triggerA) if x&1 else {}
            b=dict(self.triggerB) if x&1 else {}
            c={R[2]+j:(-1 if x.bit_count()%2 else 1) for j in range(4) if x>>j&1}
            a.update({R[0]+j-1:1 for j in range(1,4) if x>>j&1})
            b.update({R[1]+j-1:1 for j in range(1,4) if x>>j&1})
            D.append((a,b,c))
        assert expand(D)=={}
        for mode,r in enumerate(R):
            projections={tuple(sorted(q for q in t[mode] if q<r)):0 for t in D}
            assert all(len({tuple(sorted(x[m])) for x in D})==15 for m in range(3))
            a=[t[mode] for t in D if all(q<r for q in t[mode])]
            assert a==([self.triggerA] if mode==0 else [self.triggerB] if mode==1 else [])
        return D

    def witness(self,D,u,w,v,history):
        h=self.H.and_big[v];other=[k for k in self.H.at_vertex[v] if k!=h]
        assert all(not u[k] for k in self.H.at_vertex[v]);R=self.R;S=self.H.shear
        z=1-2*w[h]
        for k in other:
            S(D,h,k,2,1,-1,history);S(D,R+h,R+k,0,1,-1,history)
        S(D,h,R+h,1,0,z,history)
        for k in reversed(other):
            S(D,R+h,R+k,0,1,1,history);S(D,h,k,2,1,1,history)
        w[h]+=z
        for k in other:w[k]-=z
        assert D==self.make(u,w)

    def orient(self,D,u,w,history):
        k,l,j=self.k,self.l,self.j;R=self.R;S=self.H.shear
        assert not w[k] and not w[l]; z=1-2*u[k]
        for other,mother,direction in ((l,2*R+l,-1),(j,self.um,1)):
            S(D,k,other,2,0,direction,history)
            S(D,2*R+k,mother,1,0,direction,history)
        S(D,k,2*R+k,0,1,z,history)
        for other,mother,direction in ((j,self.um,1),(l,2*R+l,-1)):
            S(D,2*R+k,mother,1,0,-direction,history)
            S(D,k,other,2,0,-direction,history)
        u[k]+=z;u[l]-=z
        assert D==self.make(u,w)

    def activate(self,D,u,w,history):
        assert u[self.k]==0; S=self.H.shear
        S(D,self.j,self.jp,2,1,-1,history);S(D,self.xm,self.xp,0,1,-1,history)
        S(D,self.j,self.xm,1,0,1,history)
        S(D,self.xm,self.xp,0,1,1,history);S(D,self.j,self.jp,2,1,1,history)
        assert D==self.make(u,w,1)


def make_w(H,u):
    w=[0]*H.R
    for v,ks in enumerate(H.at_vertex):
        h=H.and_big.get(v)
        if h is None:w[next(k for k in ks if not u[k])]=1
        elif not u[h]:w[h]=1
        else:
            for k in ks:
                if k!=h:w[k]=1
    return w

def explicit_positive():
    H=NCL([(0,1),(1,2),(2,3),(0,3),(0,4),(1,4),(2,5),(3,5),(4,5)],[1]*4+[2]*5)
    u=[q for b in [0,1,0,0,0,0,1,0,0] for q in (b,1-b)];w=make_w(H,u)
    P=Probe(H,4,9);D=P.make(u,w);Z=P.null();history=[]
    start=list(D)+Z; n=15;A,T,counts,checks=ordinary_ballast(n,P)
    a=verify_full(A+start,T,(n*n,)*3)
    P.witness(D,u,w,0,history);P.orient(D,u,w,history);P.activate(D,u,w,history)
    assert len(history)==23
    g=Z[0]; a0,b0,c0=D[P.j]
    assert a0==g[0]==P.triggerA and b0==g[1]==P.triggerB
    D[P.j]=(a0,b0,add(c0,g[2],1))
    end=D+Z[1:]; assert len(end)==len(start)-1
    assert expand(start)==expand(end)==P.base
    b=verify_full(A+end,T,(n*n,)*3)
    return dict(n=n,brent_coefficients=[a,b],products=[15*len(A)+len(start),15*len(A)+len(end)],
                premerge_shears=len(history),affine_stencil_checks=checks,ballast_unique_quotients=counts,
                exact_null_products=len(Z),activation_and_merge_sign_digest=hashlib.sha256(repr(history).encode()).hexdigest())


def isolated_negative():
    heavy={(0,3),(1,4),(2,5)}
    E=sorted(heavy|{tuple(sorted((i,(i+1)%6))) for i in range(6)})
    H=NCL(E,[2 if e in heavy else 1 for e in E]); legal=[]
    for bits in product(range(2),repeat=len(E)):
        u=[q for b in bits for q in (b,1-b)]
        try:w=make_w(H,u)
        except StopIteration:continue
        if H.valid(u,w):legal.append(bits)
    assert legal
    first=legal[0];neighbors=[p for p in legal if sum(x!=y for x,y in zip(p,first))==1]
    assert not neighbors
    u=[q for b in first for q in (b,1-b)];w=make_w(H,u)
    k=u[:2].index(1);P=Probe(H,0,k);D=P.make(u,w)+P.null(); n=15
    A,T,counts,checks=ordinary_ballast(n,P)
    a=verify_full(A+D,T,(n*n,)*3)
    return dict(n=n,legal=len(legal),source_neighbors=len(neighbors),target_initially_outward=u[k],
                exact_products=15*len(A)+len(D),brent_coefficients=a,affine_stencil_checks=checks)

if __name__=='__main__':print(json.dumps(dict(positive=explicit_positive(),negative=isolated_negative()),sort_keys=True,separators=(',',':')))
