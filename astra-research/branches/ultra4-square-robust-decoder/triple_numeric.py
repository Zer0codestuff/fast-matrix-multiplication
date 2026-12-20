#!/usr/bin/env python3
"""Exploratory variable-projection solver for the exact 20-product target."""
from pathlib import Path
from random import Random
import sys,json,time
import numpy as np
from scipy.optimize import minimize
from triple_packet import packet,check
C=Path(__file__).resolve().parent

def warm(seed,k,iters=350):
    r=np.random.default_rng(seed)
    R=packet();check(R)
    U=tuple(np.array([t[i]for t in R],dtype=float)for i in range(3))
    T=np.einsum('si,sj,sk->ijk',*U)
    X,Y,Z=U
    index=np.array([i for i in range(21)if i!=k])
    Y=Y[index];Z=Z[index]
    hist=[];best=(1e10,None)
    def clean(B,C):
        B=B/np.linalg.norm(B,axis=1)[:,None]
        C=C/np.linalg.norm(C,axis=1)[:,None]
        return B,C
    def fun(L,T0,ret=False):
        B=L[:240].reshape(20,12)
        C=L[240:].reshape(20,12)
        P=np.einsum('si,sj->sij',B,C).reshape(20,144)
        G=P@P.T
        M=T0@P.T
        try:X=np.linalg.solve(G + np.eye(20)*1e-14,M.T).T
        except np.linalg.LinAlgError:X=M@np.linalg.pinv(G)
        E=X@P-T0
        e=float(np.sum(E*E))
        if ret:return X,B,C,e,float(np.max(abs(E))),int(np.linalg.matrix_rank(P,tol=1e-6))
        X= X.T
        E3=E.reshape(8,12,12)
        gB=2*np.einsum('si,ijk,sk->sj',X,E3,C)
        gC=2*np.einsum('si,ijk,sj->sk',X,E3,B)
        return e,np.r_[gB.ravel(),gC.ravel()]
    if seed%4==0:
        t=0.1+r.random()*0.1
    elif seed%4==1:t=0.03
    elif seed%4==2:t=0.4
    else:t=0
    Y=Y+r.normal(0,t,Y.shape)
    Z=Z+r.normal(0,t,Z.shape)
    Y,Z=clean(Y,Z)
    L=np.r_[Y.ravel(),Z.ravel()]
    v=np.einsum('i,j,k->ijk',*(U[i][k]for i in range(3))).reshape(8,144)
    T0=T.reshape(8,144)
    if seed%3==0:
        stages=(0.2,0.5,0.8,1)
    else:stages=(1,)
    for h in stages:
        t0=T0-(1-h)*v
        ans=minimize(fun,L,args=(t0,),method='L-BFGS-B',jac=True,
                     options=dict(maxiter=iters,maxls=25,ftol=1e-13,gtol=1e-8,maxcor=20))
        X,Y,Z,e,m,q=fun(ans.x,t0,True)
        Y,Z=clean(Y,Z);L=np.r_[Y.ravel(),Z.ravel()]
        hist.append((h,e,m,q))
    return fun(L,T0,True),hist

def main(seed,N):
    score=1e9;r=Random(seed);out=[]
    for i in range(N):
        s=r.randrange(1<<32);j=i%21
        (X,B,C,e,m,q),h=warm(s,j)
        out.append([i,s,j,e,m,q,h])
        if e<score:
            score=e;print(i,'seed',s,'omit',j,'squared',e,'peak',m,'rank',q,flush=True)
            np.savez_compressed(C0/f'triple-numeric-best-{seed}.npz',A=X,B=B,C=C)
        if e<1e-11:
            print('candidate requiring exact lift',i,e,m,flush=True);break
        if i%50==49:print('checked',i+1,'best',score,flush=True)
    (C0/f'triple-numeric-{seed}.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
    print('done',len(out),'best',score,flush=True)
if __name__=='__main__':
    C0=Path(__file__).resolve().parent
    main(*map(int,sys.argv[1:]))
