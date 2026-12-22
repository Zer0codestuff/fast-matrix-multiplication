#!/usr/bin/env python3
"""Numerical only: 7 independently moving tangent packets + 8 regular dyads."""
import argparse,json,time
from itertools import product
import numpy as np
from pathlib import Path
from verify_C1157_octonion_rational_23_self_contained import target,A,D,F,fixed_exact,shifted,shift

def start():
    z=16**(-1/3)
    W=np.array([shifted(A,g) for g in range(7)],float).transpose(1,2,0)*z
    V=np.array([shifted(tuple(shift(a,d) for a,d in zip(A,D)),g) for g in range(7)],float).transpose(1,2,0)*z
    L=np.array([shifted(F,g) for g in range(7)]+[tuple(row for row in r) for w,r in fixed_exact()],float).transpose(1,2,0)*z
    L[0,:,-1]*=2
    return W,V,L

def ou(A,B,C):return np.einsum('ir,jr,kr->ijk',A,B,C,optimize=False)
def val(W,V,L):
    a,b,c=W;u,v,w=V
    return (ou(u,b,c)+ou(a,v,c)+ou(a,b,w)+ou(*L)).reshape(512)

E=np.eye(8)
I=np.eye(512)
def jac(W,V,L):
    a,b,c=W;u,v,w=V
    f0=lambda B,C:np.einsum('ip,jr,kr->ijkpr',E,B,C,optimize=False)
    f1=lambda A,C:np.einsum('ir,jp,kr->ijkpr',A,E,C,optimize=False)
    f2=lambda A,B:np.einsum('ir,jr,kp->ijkpr',A,B,E,optimize=False)
    return np.concatenate([m.reshape(512,-1) for m in (f0(v,c)+f0(b,w),f1(u,c)+f1(a,w),f2(u,b)+f2(a,v),f0(b,c),f1(a,c),f2(a,b),f0(L[1],L[2]),f1(L[0],L[2]),f2(L[0],L[1]))],axis=1)

def move(X,u):
    ret=[];i=0
    for a in X:
        ret+=[a+u[i:i+a.size].reshape(a.shape)];i+=a.size
    return ret

def fit(X,T,n):
    rr=val(*X)-T;err=np.linalg.norm(rr); J=jac(*X); JJ=J@J.T
    lam=max(1e-12,.001*err); accepted=0
    for t in range(n):
        u=J.T@np.linalg.solve(JJ+lam*I,-rr)
        X2=move(X,u); vv=val(*X2)-T;ee=np.linalg.norm(vv)
        if ee<err:
            lam=max(lam*.7,1e-14); X=X2;err=ee;rr=vv;accepted+=1
            if err<2e-10:break
            J=jac(*X);JJ=J@J.T
        else:lam*=3
    return float(err),X,accepted

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--loops',type=int,default=10);a=p.parse_args()
    TT=np.array([target(i,j,k) for i,j,k in product(range(8),repeat=3)],float)
    W,V,L=start();assert np.linalg.norm(val(W,V,L)-TT)<1e-12
    out=[]; rng=np.random.default_rng(1162)
    for i in [8,7,0]:
        missing=ou(*L[:,:,i:i+1]).reshape(512);R0=np.delete(L,i,axis=2)
        accepted_best=0;best=None
        for trial in range(a.loops):
            X=(W,V,R0) if trial==0 else tuple(Z+(.025*trial)*rng.standard_normal(Z.shape) for Z in (W,V,R0)); s=0;step=.075; SS=[]
            if trial<5:
                for h in range(40):
                    ss=min(1.,s+step); e,Y,ng=fit(X,TT-(1-ss)*missing,80)
                    if e<1e-8:
                        X=Y;s=ss;step=min(.16,step*1.35);SS+=[(h,s,e,ng)]
                    else:step*=.54
                    if s==1 or step<1e-4:break
            er,X,ng=fit(X,TT,320)
            if best is None or er<best:
                best=er;np.savez(f'C-FMM-1162-WIP-PACKET22-DELETE-{i}.npz',W=X[0],V=X[1],L=X[2],residual=er,homotopy=s)
            out.append(dict(deleted=i,trial=trial,final=er,accepted=ng,s=s,samples=SS,max_entry=max(float(abs(z).max()) for z in X)))
            Path('C-FMM-1162-WIP-UNLINKED-PACKET22.json').write_text(json.dumps(out,indent=2)+'\n')
            print(i,trial,'s',s,'err',er,flush=True)
