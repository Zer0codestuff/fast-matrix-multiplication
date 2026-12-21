#!/usr/bin/env python3
"""Exact three-slab replay, adjacent ambiguity and separated marks, over Q."""
from itertools import product
from random import Random
import numpy as np
from sympy import Matrix, Poly, QQ, symbols
from sympy.polys.matrices import DomainMatrix
from rational_local_list import chart_fixture, local_list, inv, eye

n=3;d=9;r=2
I=eye(n);Id=eye(d)
basis=np.eye(d,dtype=np.int64)
vecI=np.eye(n,dtype=np.int64).ravel()
swap=basis[[j*n+i for i,j in product(range(n),repeat=2)]].astype(object)
u=symbols('u:3');v=symbols('v:3');z=symbols('z')
Ring=QQ.poly_ring(z,*u,*v)
rng=Random(620176)
counts=[0,0,0]

def ints(A):
    B=np.asarray(A,dtype=object)
    C=B.astype(np.int64)
    assert np.array_equal(B,C)
    return C

def rr(A):
    return DomainMatrix.from_list_sympy(*A.shape,A.tolist()).rank()

def margins(E,axes):
    out=[]
    for a in axes:
        A=np.moveaxis(E,a,0).reshape(d,-1).T
        U=np.unique(ints(A),axis=0)
        out.append(rr(U))
    return out

def samples(T,free,fixed):
    axes=list(range(T.ndim))
    for a,w in sorted(fixed.items(),reverse=True):
        assert len(w)==d and np.any(w)
        k=np.flatnonzero(w)
        if len(k)==1:
            T=np.take(T,int(k[0]),axis=a)*int(w[k[0]])
        else:
            T=np.tensordot(T,ints(w),axes=(a,0))
        axes.pop(a)
    return T.transpose([axes.index(i)for i in free])

def chart(seed):
    R=Random(seed);G=np.eye(d,dtype=np.int64)
    for _ in range(7):
        a,b=R.sample(range(d),2);G[a]+=R.choice((-1,1))*G[b]
    assert rr(G)==d
    return G,ints(inv(G.astype(object))@vecI)

def physical(O,G,J):
    Z=G@O@J;A=Z[:n,:n]
    if np.array_equal(Z,np.kron(I,A)):return A

def generated(M,N):
    W=[I]
    for _ in range(d):
        Z=W+[A@Q for A in W for Q in (M,N)]
        T=Matrix([list(A.ravel())for A in Z])
        J=T.T.rref()[1]
        if len(J)==d:return True
        if len(J)==len(W):return False
        W=[Z[j]for j in J]
    return False

def spectra(W):
    D=[[Ring.from_sympy((z if i==j else 0)-sum(
        W[n*i+k,n*j+l]*u[k]*v[l]for k,l in product(range(n),repeat=2)))
        for j in range(n)]for i in range(n)]
    F=Poly(Ring.to_sympy(DomainMatrix(D,(n,n),Ring).det()),z,*u,*v,domain=QQ)
    L=[]
    for f,m in F.factor_list()[1]:
        if f.degree(z)!=1 or m<n-r:continue
        p=Poly(f.as_expr(),z)
        if not p.LC().is_Rational:continue
        q=Poly(-p.TC()/p.LC(),*u,*v,domain=QQ)
        H=np.array([[q.coeff_monomial(a*b)for b in v]for a in u],dtype=object)
        if q.as_expr()==sum(H[i,j]*u[i]*v[j]for i,j in product(range(n),repeat=2)):L.append(H)
    return L

class Pivot:
    def __init__(self,T,ref,G):
        self.T=T.astype(object);self.b=ref@self.T.reshape(d,-1);self.b=self.b.reshape(d,d)
        self.bi=inv(self.b);self.G=G;self.J=inv(G)
        for e in basis:assert physical(self.op(e),self.G,self.J)is not None
        assert np.array_equal(self.op(ref),Id)
    def op(self,w):
        return self.bi@(w@self.T.reshape(d,-1)).reshape(d,d)
    def compatible_generators(self,w1,w2):
        return generated(*[physical(self.op(x),self.G,self.J)for x in (w1,w2)])
    def recover(self,Ob,raw,order):
        counts[0]+=1
        P=[self.op(x)for x in raw]
        assert np.array_equal(P[0],Id)
        U=spectra(self.G@self.bi@Ob[0]@self.J)
        counts[1]+=len(U)
        good=[]
        for M in U:
            H=self.J@np.kron(I,M)@self.G
            E=[S-self.b@(X@H if order=='PH' else H@X) for S,X in zip(Ob,P)]
            if rr(np.hstack(E))<=r and rr(np.vstack(E))<=r:good.append(H)
            else:counts[2]+=1
        assert len(good)<=1
        return good[0] if good else None

def common_probes(ref,Cs):
    for _ in range(50):
        x,y=[np.array([rng.randrange(-3,4)for _ in range(d)],dtype=np.int64)for i in range(2)]
        if all(c.compatible_generators(x,y)for c in Cs):return [ref,x,y]
    raise AssertionError('no common physical generators')

def synthetic():
    _,T,_,_,_=chart_fixture()
    P=Pivot(T,vecI,Id)
    raw=[vecI,np.diag([1,2,3]).ravel(),np.roll(np.eye(3,dtype=np.int64),1,axis=0).ravel()]
    assert P.compatible_generators(*raw[1:])
    O=[P.b@(P.op(w)+w[0]*np.diag([1]+[0]*8))for w in raw]
    L=spectra(P.G@P.bi@O[0]@P.J)
    assert len(L)==2
    assert np.array_equal(P.recover(O,raw,'PH'),Id)
    print('negative control: two exact spectral lifts at first slab, only one passes both joint ranks',flush=True)

def fused(T,F):
    U=[]
    for a,b,c in product(range(d),repeat=3):
        U.append((F[0][:,a].reshape(n,n)@F[1][:,b].reshape(n,n)@F[2][:,c].reshape(n,n)).ravel())
    return (np.array(U,dtype=np.int64)@ints(T).reshape(d,-1)).reshape((d,)*5)

def adjacent():
    S,L=local_list()
    templates=chart_fixture()[-1]
    G=[chart(s)[0]for s in (5211,5190,2040)]
    refs=[ints(inv(A.astype(object))@vecI)for A in G]
    T=fused(S,G)
    base=samples(T,(1,3,4),{0:refs[0],2:refs[2]})
    assert np.array_equal(base,(G[1].T@ints(S).reshape(d,-1)).reshape(d,d,d))
    C=[]
    for H in L:
        U=(G[1].T@ints(H).reshape(d,-1)).reshape(d,d,d)
        for Gc in templates:
            J=inv(Gc)
            B=(refs[1]@U.reshape(d,-1)).reshape(d,d).astype(object)
            W=inv(B)@U.reshape(d,d,d)
            if all(physical(X,J,Gc)is not None for X in W):
                C.append(Pivot(U,refs[1],J));break
        else:raise AssertionError('fixture C chart not found')
    raw=common_probes(refs[1],C)
    slabs={}
    for i,other in ((0,2),(2,0)):
        slabs[i]=[[samples(T,(3,4),{i:e,1:x,other:refs[other]})for x in raw]for e in basis]
    _,first,second,_,_=chart_fixture()
    want=[fused(H,G)for H in (first,second)]
    exact=0;bad=0;kept=[]
    for k,c in enumerate(C):
        Hs={}
        for i,order in ((0,'PH'),(2,'HP')):
            Y=[c.recover(s,raw,order)for s in slabs[i]]
            if any(y is None for y in Y):break
            if rr(np.array([y.ravel()for y in Y],dtype=object))!=d:break
            Hs[i]=[ints(y)for y in Y]
        if len(Hs)!=2:
            bad+=1;print('adjacent branch rejected by joint slabs or site chart',k,flush=True);continue
        b=ints(c.b);P=[ints(c.op(e))for e in basis]
        Pred=np.array([b@Hs[2][q]@P[p]@Hs[0][j]
            for j,p,q in product(range(d),repeat=3)],dtype=np.int64).reshape((d,)*5)
        R=margins(T-Pred,(3,4))
        if max(R)>r:
            bad+=1;print('adjacent branch rejected by dense full residual',k,R,flush=True);continue
        kept.append(Pred)
        exact+=Pred.size
        print('adjacent five-site native candidate',k,'full marked ranks',R,'coefficients',Pred.size,flush=True)
    assert len(kept)+bad==len(C)
    assert all(any(np.array_equal(w,A)for A in kept)for w in want)
    for i in range(len(kept)):
        for j in range(i):assert not np.array_equal(kept[i],kept[j])
    print('complete adjacent replay: local candidates',len(C),'full candidates',len(kept),'exact coefficient comparisons',exact,flush=True)

def separated():
    G=[];refs=[]
    for s in (6113,6155,6127,6147,6120,6199):
        A,b=chart(s);G.append(A);refs.append(b)
    F=[A.T.reshape(d,n,n)for A in G]
    bound=n**6*max(int(np.max(np.abs(x)))for x in F)**6
    assert bound<2**31
    T=np.einsum('aij,bjk,ckl,dlm,emn,fni->abcdef',*F,optimize=True)
    T0=T.copy()
    # Both terms are zero in each pivot calibration but each affects its
    # own arc's other site. Their B/C coefficient rays are independent.
    def tensor(fs):
        out=np.array(fs[0],dtype=np.int64)
        for a in fs[1:]:out=np.multiply.outer(out,a)
        return out
    E=tensor([G[0][0],G[1][0],G[2][1],G[3][0],G[4][0],G[5][0]])
    E-=tensor([G[0][2],G[1][0],G[2][0],G[3][4],G[4][0],G[5][1]])
    assert margins(E,(0,3))==[2,2]
    T+=E
    left=samples(T,(1,0,3),{i:refs[i]for i in (2,4,5)})
    right=samples(T,(4,0,3),{i:refs[i]for i in (1,2,5)})
    assert np.array_equal(left,samples(T0,(1,0,3),{i:refs[i]for i in (2,4,5)}))
    assert np.array_equal(right,samples(T0,(4,0,3),{i:refs[i]for i in (1,2,5)}))
    L=Pivot(left,refs[1],swap@G[3]);R=Pivot(right,refs[4],G[3].astype(object))
    assert np.array_equal(L.b,R.b)
    for e,f in product(basis,repeat=2):
        assert np.array_equal(L.op(e)@R.op(f),R.op(f)@L.op(e))
    recovered=[]
    for p,i,J,order in ((1,2,L,'PH'),(4,5,R,'HP')):
        raw=common_probes(refs[p],[J]);H=[]
        for e in basis:
            fixed={j:refs[j]for j in (1,2,4,5)if j not in (p,i)}
            H.append(J.recover([samples(T,(0,3),{**fixed,p:x,i:e})for x in raw],raw,order))
        assert not any(h is None for h in H)
        recovered.append([ints(h)for h in H])
    LM=np.array([[ints(L.op(e))@h for h in recovered[0]]for e in basis])
    RM=np.array([[h@ints(R.op(e))for h in recovered[1]]for e in basis])
    Pred=np.einsum('bu,pruv,qsvc->bprcqs',ints(L.b),LM,RM,optimize=True)
    assert np.array_equal(T0,Pred)
    assert margins(T-Pred,(0,3))==[2,2]
    print('separated six-site native replay: both arc orders, exact marked ranks 2,2; all',Pred.size,'coefficients',flush=True)

if __name__=='__main__':
    synthetic()
    adjacent()
    separated()
    print('directions tested, exact eligible eigenvalue factors, joint rejections',counts,flush=True)

