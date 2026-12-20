#!/usr/bin/env python3
"""Low-rank block repetition correction and two-chart robust multiplication recovery."""
from itertools import product
from random import Random
import numpy as np
from mod_exact import P,rank,rref,inverse,det,act
from decoder_replay import target,randmat,junction,jordan_chart

def pivot_rect(A,p=P):
    _,cols=rref(A,p)
    _,rows=rref(A[:,cols].T,p) if cols else (None,[])
    assert len(rows)==len(cols)
    return rows,cols

def repeated_decode(Z,n,r,R,p=P,*,generic=False):
    """Given I_n tensor M plus ordinary matrix error rank <=r, recover M."""
    for attempt in range(1,151):
        L=randmat(n,R,p)
        V=np.kron(L,np.eye(n,dtype=np.int64))
        W=np.kron(inverse(L,p),np.eye(n,dtype=np.int64))
        Y=V@Z%p@W%p
        k=1 if generic else r
        I=list(range(n*k));J=list(range(n*k,2*n*k));K=list(range(2*n*k,2*n*k+n))
        cross=Y[np.ix_(I,J)]
        a,b=pivot_rect(cross,p)
        if generic and len(a)!=r:continue
        if a:
            aa=[I[i]for i in a];bb=[J[j]for j in b]
            W0=Y[np.ix_(K,bb)]@inverse(Y[np.ix_(aa,bb)],p)%p@Y[np.ix_(aa,K)]%p
        else:W0=np.zeros((n,n),dtype=np.int64)
        M=(Y[np.ix_(K,K)]-W0)%p
        if rank(Z-np.kron(np.eye(n,dtype=np.int64),M),p)<=r:
            return M,attempt,len(a)
    return None

def recover(S,n,r,charts,R,p=P,*,generic=False):
    """Two chart matrices for dual modes B,C; A arbitrary. Returns verified completion."""
    d=n*n
    trans=np.array([j*n+i for i,j in product(range(n),repeat=2)])
    for e in product((False,True),repeat=2):
        X=[C[:,trans]if b else C for C,b in zip(charts,e,strict=True)]
        F=act(S,[np.eye(d,dtype=np.int64),X[0].T,X[1].T],p)
        Q=junction(F.transpose(1,2,0),n,p)
        if Q is None:continue
        # Coefficients in standard Y after acting on dual input Y -> Y Q^-1.
        Ymap=np.kron(np.eye(n,dtype=np.int64),inverse(Q,p).T)
        F=act(F,[np.eye(d,dtype=np.int64),Ymap.T,np.eye(d,dtype=np.int64)],p)
        # Reorder B (j,k) -> (k,j); C already (k,i).
        H=np.take(F,trans,axis=1)
        G = randmat(d,R,p) if generic else np.eye(d,dtype=np.int64)
        H = act(H,[G,np.eye(d,dtype=np.int64),np.eye(d,dtype=np.int64)],p)
        T=np.zeros_like(H);D=[];rec=[]
        for i in range(d):
            q=repeated_decode(H[i],n,r,R,p,generic=generic)
            if q is None:break
            M,tries,loc=q;D.append(M.ravel());rec.append((tries,loc))
            T[i]=np.kron(np.eye(n,dtype=np.int64),M)
        if len(D)!=d or rank(D,p)!=d:continue
        T=np.take(T,trans,axis=1)
        invB=inverse((X[0]@Ymap)%p,p).T
        invC=inverse(X[1],p).T
        Z=act(T,[np.eye(d,dtype=np.int64),invB,invC],p)
        Z=act(Z,[inverse(G,p),np.eye(d,dtype=np.int64),np.eye(d,dtype=np.int64)],p)
        if any(rank(np.moveaxis(S-Z,j,0).reshape(d,-1),p)>r for j in (1,2)):continue
        return Z,e,rec
    raise AssertionError('no verified two-chart decoder orientation')

def high_fixture(n,r,R,p=P):
    d=n*n;T=target(n);G=[randmat(d,R,p)for _ in range(3)]
    H=act(T,G,p)
    if r:
        # Unrestricted third marginal of size r^2 is attained. In particular
        # the size-8 fixture has corrupt A marginal 9, so no low-A assumption.
        A=randmat(d,R,p)[:,:r*r]
        B=randmat(d,R,p)[:,:r]
        C=randmat(d,R,p)[:,:r]
        K=np.eye(r*r,dtype=np.int64).reshape(r*r,r,r)
        E=act(K,[A,B,C],p)
    else:E=np.zeros_like(H)
    m=tuple(rank(np.moveaxis(E,k,0).reshape(d,-1),p)for k in range(3))
    assert m==(r*r,r,r)
    return (H+E)%p,H,G,m

def known_test(n,r,R,p=P):
    S,H,G,m=high_fixture(n,r,R,p);d=n*n
    charts=[inverse(X.T,p)for X in G[1:]]
    for i in range(2):
        X=np.kron(randmat(n,R,p),randmat(n,R,p))%p
        if R.randrange(2):X=X[:,[j*n+k for k,j in product(range(n),repeat=2)]]
        charts[i]=charts[i]@X%p
    Z,e,L=recover(S,n,r,charts,R,p)
    assert np.array_equal(Z,H)
    print('two-chart high-third exact',n,'defect margins',m,'orientation',e,
          'max reference attempts',max(t for t,_ in L),'checked coefficients',n**6,flush=True)

def full_test(seed,n=3,r=1,p=P):
    R=Random(seed);S,H,_,m=high_fixture(n,r,R,p)
    chart=[];tries=[]
    for a in (1,2):
        X,y=jordan_chart(np.moveaxis(S,a,0),n,r,R,p)
        chart.append(X);tries.append(y)
    Z,e,L=recover(S,n,r,chart,R,p)
    assert np.array_equal(Z,H)
    print('full blind two-chart exact',n,'defect margins',m,'orientation',e,'jets',tries,
          'max reference attempts',max(t for t,_ in L),'checked coefficients',n**6,flush=True)

if __name__=='__main__':
    import sys
    seed=int(sys.argv[1])if len(sys.argv)>1 else 116097
    full_test(seed)
    R=Random(seed+705)
    for n,r in ((3,0),(5,2),(6,2),(7,3),(8,3),(9,4)):
        known_test(n,r,R)
