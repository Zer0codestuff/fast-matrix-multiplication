#!/usr/bin/env python3
"""Numerical only: a six-site subpacket of C1157 at 11 products would give border 22."""
import argparse,json,time
from itertools import product
import numpy as np
from pathlib import Path
from verify_C1160_octonion_local_compression import support
N=7;E=np.eye(N);I=np.eye(N**3)

def ou(A,B,C):return np.einsum('ir,jr,kr->ijk',A,B,C,optimize=False)

def val(X):
    A,B,C,D,G,H,L,M,P=X
    return (ou(D,B,C)+ou(A,G,C)+ou(A,B,H)+ou(L,M,P)).reshape(N**3)

def jac(X):
    A,B,C,D,G,H,L,M,P=X
    f0=lambda B,C:np.einsum('ip,jr,kr->ijkpr',E,B,C,optimize=False)
    f1=lambda A,C:np.einsum('ir,jp,kr->ijkpr',A,E,C,optimize=False)
    f2=lambda A,B:np.einsum('ir,jr,kp->ijkpr',A,B,E,optimize=False)
    return np.concatenate([m.reshape(N**3,-1) for m in (f0(G,C)+f0(B,H),f1(D,C)+f1(A,H),f2(D,B)+f2(A,G),f0(B,C),f1(A,C),f2(A,B),f0(M,P),f1(L,P),f2(L,M))],axis=1)

def move(X,u):
    ret=[];i=0
    for a in X:
        ret+=[a+u[i:i+a.size].reshape(a.shape)];i+=a.size
    return ret

def fit(X,T,n):
    rr=val(X)-T;err=np.linalg.norm(rr); J=jac(X); JJ=J@J.T
    lam=max(1e-12,.001*err); accepted=0
    for k in range(n):
        u=J.T@np.linalg.solve(JJ+lam*I,-rr)
        X2=move(X,u); vv=val(X2)-T;ee=np.linalg.norm(vv)
        if ee<err and max(float(abs(z).max(initial=0)) for z in X2)<1000:
            lam=max(lam*.64,1e-14); X=X2;err=ee;rr=vv;accepted+=1
            if err<2e-10:break
            J=jac(X);JJ=J@J.T
        else:lam*=3
    ss=np.linalg.svd(J,compute_uv=False)
    return float(err),X,accepted,float(ss[-1])

if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--loops',type=int,default=5);a=p.parse_args()
    ind=list(range(1,7));w=np.array([E[:,ind]]*3);v=np.array([E[:,[(i+s)%7 for i in ind]] for s in (2,4,1)])
    T=np.zeros((N,)*3)
    for i in ind:
        for s in support(i):T[s]=1.
    T=T.reshape(N**3); assert np.linalg.norm(val([*w,*v,*[np.zeros((N,0))]*3])-T)<1e-12
    out=[]; rng=np.random.default_rng(1165); best=None
    for cnt in (5,4,2,0):
        for trial in range(a.loops):
            can1=np.delete(np.arange(6),trial%6);reg=[trial%6]+list(can1[:5-cnt]);tan=list(can1[5-cnt:]);s=.30 if trial%3==0 else .7 if trial%3==1 else 0.1
            ww=w[:,:,reg];vv=v[:,:,reg];half=(2*s)**(-1/3)
            plus=half*(ww+s*vv); minus=half*(ww-s*vv);minus[0]*=-1
            RR=np.concatenate([plus,minus],axis=2)[:,:,1:]
            X=(*w[:,:,tan],*v[:,:,tan],*RR)
            if trial:X=tuple(z+.03*trial*rng.standard_normal(z.shape) for z in X)
            assert 2*X[0].shape[1]+X[6].shape[1]==11
            er,X,ng,sg=fit(X,T,460)
            if best is None or er<best:
                best=er;np.savez(f'C-FMM-1165-WIP-BEST11.npz',W=np.array(X[:3]),V=np.array(X[3:6]),L=np.array(X[6:]),residual=er,t=s)
            out.append(dict(tangent_packets=cnt,init_t=s,trial=trial,final=er,accepted=ng,smin=sg,max_entry=max(float(abs(z).max(initial=0)) for z in X)))
            Path('C-FMM-1165-WIP-SIX-SITE11.json').write_text(json.dumps(out,indent=2)+'\n')
            print(out[-1],flush=True)
            if er<1e-10:raise SystemExit
