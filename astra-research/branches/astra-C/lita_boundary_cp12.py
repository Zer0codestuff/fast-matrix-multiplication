"""Bounded numerical search for 12-term decomposition of a 13-term verified boundary.
Numerical residuals are diagnostics, not exact schemes.
"""
from collections import Counter
from pathlib import Path
from itertools import product
import sys,json,time
import numpy as np
from scipy.optimize import least_squares
from lita_exact_block_rank import read,BASE,OLD,dense
from lita_triangle_bridge import try_bridge

def data(n):
    d=n//2;R=(n**3+9*n*n+17*n)//3+4;s=(n-2,n,n);bb=R-16*d-1
    pth=OLD/'schemes'/f'{n-2}x{n}x{n}_m{bb}_Q.txt.gz'
    _,D=read(pth);first=bb-(26*d-58)-4;B=D[first:first+14];idx=[4,6,5,11,0]
    Q=[(B[i][0],B[i][3],B[i][1],B[i][2]) for i in idx]
    V=try_bridge(Q[:2],Q[2:4],Q[4:],Counter());assert len(V)==4
    T=[u for i,u in enumerate(B) if i not in idx]+[(w,b,c,a) for w,a,b,c in V];assert len(T)==13
    out=[];P=[]
    Ms=[];N=len(T)
    for ax in range(3):
        n=max(max(t[1+ax][::2]) for t in T)+1
        X=np.zeros((N,n))
        for i,k in enumerate(T):
            v=dense(k[1+ax]);X[i,list(v)]=list(v.values())
        X/=np.linalg.norm(X,axis=1)[:,None]
        U,S,Vt=np.linalg.svd(X,full_matrices=False);G=Vt[S>1.e-9]
        X0=X@G.T
        Ms.append(X0)
        axis=np.array([np.linalg.norm(list(dense(t[1+ax]).values())) for t in T]);P.append(axis)
    w=np.array([float(t[0]) for t in T]);w*=P[0]*P[1]*P[2]
    w=np.cbrt(w)
    sz=np.linalg.norm(np.einsum('ri,rj,rk->ijk',*(u*w[:,None] for u in Ms)))
    out=[u*w[:,None]/sz**(1/3) for u in Ms]
    return out,T

def fit(n,y,test):
    dims=tuple(U.shape[1] for U in y);dims0=np.cumsum([0,*dims]);r=12
    T=np.einsum('ri,rj,rk->ijk',*y);A,B,C=dims
    def row(z):
        m=z.reshape(r,-1);return [m[:,dims0[i]:dims0[i+1]] for i in range(3)]
    def fun(z):
        return (np.einsum('ri,rj,rk->ijk',*row(z))-T).ravel()
    def jac(z):
        U,V,W=row(z);N=np.zeros((r,A+B+C,A,B,C),dtype=np.float64)
        a=np.arange(A);b=np.arange(B);c=np.arange(C)
        N[:,a,a,:,:]=np.einsum('rj,rk->rjk',V,W)[None,:,:,:].transpose(1,0,2,3) if False else np.einsum('rj,rk->rjk',V,W)[:,None,:,:]
        for j in range(B):N[:,A+j,:,j,:]=np.einsum('ri,rk->rik',U,W)
        for k in range(C):N[:,A+B+k,:,:,k]=np.einsum('ri,rj->rij',U,V)
        return N.reshape(r*(A+B+C),-1).T
    rng=np.random.default_rng(4307);out=[]
    # First test dropping the smaller terms to avoid spending on all rank-12 basins.
    mag=np.prod(np.stack([np.linalg.norm(U,axis=1) for U in y]),axis=0)
    choices=np.argsort(mag)
    for step in range(test):
        h=int(choices[step%13]);keep=[j for j in range(13) if j!=h]
        x=np.column_stack([U[keep] for U in y]);dist0=float(np.linalg.norm(fun(x.ravel())))
        if step>=13:x+=rng.normal(0,.01,x.shape)
        z=least_squares(fun,x.ravel(),jac=jac,method='lm',max_nfev=160,ftol=1.e-11,xtol=1.e-11,gtol=1.e-11)
        err=float(np.linalg.norm(z.fun));v=dict(seed=step,omitted=h,initial=dist0,residual=err,nfev=z.nfev,peak=float(abs(z.x).max()));out.append(v)
        print(n,dims,v,flush=True)
        if step==0 or err==min(o['residual'] for o in out):np.save(BASE/f'C-FMM-19-boundary-cp12-n{n}-best.npy',z.x)
        if err<1.e-12:break
    return dict(n=n,dims=dims,results=out)

if __name__=='__main__':
    n=int(sys.argv[1]) if len(sys.argv)>1 else 16;count=int(sys.argv[2]) if len(sys.argv)>2 else 6
    y,d=data(n);Z=fit(n,y,count)
    with (BASE/f'C-FMM-19-boundary-cp12-n{n}-{count}.json').open('x') as out:json.dump(Z,out,indent=2);out.write('\n')
