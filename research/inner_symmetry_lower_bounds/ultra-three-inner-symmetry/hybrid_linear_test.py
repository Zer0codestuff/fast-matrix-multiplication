#!/usr/bin/env python3
"""Exact hybrid linear orbit checks and nonzero-weight evaluation formulas."""
import argparse,hashlib,json
from itertools import product,combinations_with_replacement
from collections import Counter
from transvection_test import F
from full_linear_test import lines,ip,first,build as pair_build
def spairs(n):return list(combinations_with_replacement(range(n),2))
def sq(F,v):return tuple(F.m(v[i],v[j]) for i,j in spairs(len(v)))
def ox(F,u,v):return tuple(F.m(a,b) for a,b in product(u,v))
def isum(F,x,y,a=1):return tuple(F.s(b,F.m(a,c)) for b,c in zip(x,y))
def target(n):
    S=spairs(n)
    return tuple(int(i==j)*(2 if i[0]==i[1] else 1) for i in S for j in S)
class Basis:
    def __init__(self,F):
        self.F=F;self.D={};self.B=[]
    def reduce(self,A,want):
        F=self.F;v=list(A);cs=[0]*len(self.B)
        for k in range(len(v)):
            z=v[k]
            if not z:continue
            if k not in self.D:return v,cs,k
            t,w=self.D[k]
            v=[F.s(u,F.N[F.m(z,b)]) for u,b in zip(v,t)]
            if want:
                for i,b in enumerate(w):cs[i]=F.s(cs[i],F.m(z,b))
        return v,cs,None
    def add(self,A,tag,track=True):
        F=self.F;v,c,k=self.reduce(A,track)
        if k is None:return False
        a=F.inv(v[k]);w=[F.m(a,F.N[x]) for x in c]+[a]
        self.D[k]=([F.m(a,x) for x in v],w);self.B.append(tag);return True
    def solve(self,A):
        v,c,k=self.reduce(A,True);assert k is None
        return c
def pairdata(F,n,incident):
    for u in lines(F,n):
        j=first(u)
        freev=lines(F,n-1) if incident else product(range(F.q),repeat=n-1)
        for f in freev:
            v=list(f);v.insert(j,0);v[j]=F.s(0 if incident else 1,F.N[ip(F,u,v)])
            yield u,tuple(v),f
def native_square_basis(F,n,incident):
    B=Basis(F)
    lim=len(spairs(n))**2-(n*n if incident else 0)
    for u,v,f in pairdata(F,n,incident):
        B.add(ox(F,sq(F,u),sq(F,v)),(u,v,f))
        if len(B.B)==lim:break
    assert len(B.B)==lim
    return B
def chart(F,d,planes=False):
    B=Basis(F);xs=list(product(range(F.q),repeat=d));used=set()
    nvar=len(spairs(d+1))
    w=2 if planes else 1
    for x in xs:
        if planes and x[w:] in used:continue
        if B.add(sq(F,(1,)+x),x):
            used.add(x[w:])
            if len(B.B)==nvar:break
    assert len(B.B)==nvar
    return B,xs,w
def fill(F,target,C):
    B,points,w=C;c=dict(zip(B.B,B.solve(target)));D={}
    for x in B.B:D.setdefault(x[w:],[]).append(c[x])
    baseline={line:next(a for a in range(1,F.q) if all(F.s(a,b) for b in cs)) for line,cs in D.items()}
    wt={x:F.s(baseline.get(x[w:],1),c.get(x,0)) for x in points}
    assert all(wt.values())
    cols=[(a,sq(F,(1,)+x)) for x,a in wt.items()]
    coeff=tuple(F.s(*(F.m(a,x[j]) for a,x in cols)) for j in range(len(target)))
    assert coeff==tuple(target)
    return wt
def full_chart_example(F):
    d=7;C=chart(F,d,True);B,points,w=C;s=len(spairs(d+1))
    U=[(0,)*s,tuple(int(i==17) for i in range(s)),tuple((j*j+j+1)%F.q for j in range(s))]
    for T in U:fill(F,T,C)
    return dict(q=F.q,chart_dimension=d,points=len(points),basis=len(B.B),distinct_planes=len({x[w:] for x in B.B}),
                targets=len(U),coefficients=len(U)*s,all_weights_nonzero=True)
def active_sym(F,n,incident):
    B=native_square_basis(F,n,incident)
    q=F.q;T=tuple(a%F.p for a in target(n))
    xs=lines(F,n);df=n-1 if incident else n
    W={u:(0,)*len(spairs(df)) for u in xs}
    for (u,v,f),a in zip(B.B,B.solve(T)):
        w=f if incident else (1,)+f
        W[u]=isum(F,W[u],sq(F,w),a)
    C=chart(F,df-1)
    if incident:
        other=[x for x in lines(F,df) if x[0]==0]
        subt=tuple(F.s(*(sq(F,w)[j] for w in other)) for j in range(len(spairs(df))))
    else:other=[];subt=(0,)*len(spairs(df))
    fibers={u:fill(F,isum(F,W[u],subt,F.N[1]),C) for u in xs}
    R=[]
    for u,v,f in pairdata(F,n,incident):
        a=1 if incident and f[0]==0 else fibers[u][f[1:] if incident else f]
        R.append((u,v,a))
    return R
def example(n,p,incident,return_G=False):
    F0=F(p);q=p
    S=active_sym(F0,n,incident);sv={};cols={}
    d=len(spairs(n))
    acc=[0]*(d*d);Pt=[0]*(n*n)
    for u,v,a in S:
        assert a
        uv=ox(F0,sq(F0,u),sq(F0,v))
        P=ox(F0,u,v)
        for j,s in enumerate(uv):acc[j]=(acc[j]+a*s)%p
        for j,s in enumerate(P):Pt[j]=(Pt[j]+a*s)%p
    assert acc==[a%p for a in target(n)]
    # Distinct projective coefficient leaves, and all pair lines in the chosen full orbit.
    assert len({(u,v if incident else tuple(F0.m(x,F0.inv(v[first(v)])) for x in v)) for u,v,a in S})==len(S)
    I=tuple(int(i==j) for i,j in product(range(n),repeat=2))
    E=[]
    if incident:
        assert (n+1)%p==0
        D=pair_build(F0,n);sums=[0]*(n*n)
        for u,v,a in D:
            for j,s in enumerate(ox(F0,u,v)):sums[j]=(sums[j]+a*s)%p
            assert a
        assert sums==list(I)
        for u,v,a in S:E.append((ox(F0,u,v),u,v,a))
        E.extend((I,u,v,(-a)%p) for u,v,a in D)
    else:
        lam=pow(n+1,-1,p)
        assert Pt==[((n+1)*v)%p for v in I]
        for u,v,a in S:
            A=tuple((x-lam*y)%p for x,y in zip(ox(F0,u,v),I))
            assert any(A)
            E.append((A,u,v,a))
    Z=[0]*(n*n*n*n)
    for A,u,v,a in E:
        assert a
        for i,j in product(range(n),repeat=2):
            c=A[n*i+j]*a%p
            if not c:continue
            for k,l in product(range(n),repeat=2):
                at=n*n*(n*i+j)+n*k+l
                Z[at]=(Z[at]+c*u[k]*v[l])%p
    for i,j,k,l in product(range(n),repeat=4):assert Z[n*n*(n*i+j)+n*k+l]==int(i==l and j==k)
    out=dict(q=q,n=n,resonant=incident,products=len(E),equations=n**4,full_nonzero=True,
             factor_sha256=hashlib.sha256(json.dumps(E,separators=(',',':')).encode()).hexdigest())
    return (out,E) if return_G else out
if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--factors',action='store_true');opts=P.parse_args()
    if opts.factors:
        m,e=example(2,5,False,True)
        print(json.dumps(dict(metadata=m,factors=e),indent=2))
    else:
        pairs=[]
        for F0,n in ((F(3),3),(F(3),4),(F(2,(1,1,1)),3),(F(5),3),(F(5),4)):
            B=native_square_basis(F0,n,True);c=B.solve(tuple(a%F0.p for a in target(n))) if (n+1)%F0.p==0 else []
            pairs.append(dict(q=F0.q,n=n,incident_square_span=len(B.B),symmetric_ambient=len(spairs(n))**2,
                              symmetric_sum_in_span=bool(c)))
        print(json.dumps(dict(native_examples=[example(2,5,False),example(4,5,True)],
                              incident_square_spans=pairs,affine_plane=full_chart_example(F(3))),indent=2))
