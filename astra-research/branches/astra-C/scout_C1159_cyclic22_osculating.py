#!/usr/bin/env python3
"""Numerical 22-term ansätze: two-orbit tangent + finite vs second osculating + 1 fixed."""
import argparse, json, time
from pathlib import Path
import numpy as np
from scout_C1152_jain25_remove_one import data
from scout_C1154_octonion_cyclic7 import order7,fix_scale
from scout_C1155_octonion_orbit_projected import setup

def eval(A,V,Z,F,env,osc,jac=True):
    ids,mul,tgt,proj,fixed,E=env
    aa,bb,cc=[A[j,ids[:,:,j]] for j in range(3)]
    ua,vb,wc=[V[j,ids[:,:,j]] for j in range(3)]
    ra,sb,tc=[Z[j,ids[:,:,j]] for j in range(3)]
    if not osc:
        out=(ua*bb*cc+aa*vb*cc+aa*bb*wc+ra*sb*tc).sum(axis=1)
    else:
        out=(ra*bb*cc+aa*sb*cc+aa*bb*tc+ua*vb*cc+ua*bb*wc+aa*vb*wc).sum(axis=1)
    ff=np.einsum('i,j,k->ijk',*F,optimize=False).reshape(8)
    rr=out*mul+fixed@ff-tgt
    if not jac:return rr
    def ph(j,b,c):
        return np.einsum('iju,ij,ij->iu',E[ids[:,:,j]],b,c,optimize=False)
    if not osc:
        columns=[ph(0,vb,cc)+ph(0,bb,wc),ph(1,ua,cc)+ph(1,aa,wc),ph(2,ua,bb)+ph(2,aa,vb),
                 ph(0,bb,cc),ph(1,aa,cc),ph(2,aa,bb),ph(0,sb,tc),ph(1,ra,tc),ph(2,ra,sb)]
    else:
        columns=[ph(0,sb,cc)+ph(0,bb,tc)+ph(0,vb,wc),
                 ph(1,ra,cc)+ph(1,aa,tc)+ph(1,ua,wc),
                 ph(2,ra,bb)+ph(2,aa,sb)+ph(2,ua,vb),
                 ph(0,vb,cc)+ph(0,bb,wc),
                 ph(1,ua,cc)+ph(1,aa,wc),
                 ph(2,ua,bb)+ph(2,aa,vb),
                 ph(0,bb,cc),ph(1,aa,cc),ph(2,aa,bb)]
    eye=np.eye(2)
    fj=[fixed@np.einsum('iu,j,k->ijku',eye,F[1],F[2]).reshape(8,2),
        fixed@np.einsum('i,ju,k->ijku',F[0],eye,F[2]).reshape(8,2),
        fixed@np.einsum('i,j,ku->ijku',F[0],F[1],eye).reshape(8,2)]
    J=np.c_[np.concatenate(columns,axis=1)*mul[:,None],np.concatenate(fj,axis=1)]
    return rr,J

def prep(A,V,Z,F,osc):
    n=np.maximum(np.linalg.norm(A,axis=1),1e-14)
    mul=1/n;p=mul.prod();A=A*mul[:,None]
    if osc:
        V=V*mul[:,None]/np.sqrt(p)
        Z=Z*mul[:,None]/p
    else:
        V=V*mul[:,None]/p
        vv=np.sum(A*V,axis=1);V+=(np.mean(vv)-vv)[:,None]*A
        Z=fix_scale(Z[None])[0]
    return A,V,Z,fix_scale(F[None])[0]

def fit(env,numerical,osc,seed,steps):
    rng=np.random.default_rng(seed)
    mode=seed%3
    if not osc and mode!=2:
        A,V,Z=[numerical[k].copy() for k in ('base','derivative','finite')]
        eps=.02 if mode else .25
        A+=eps*rng.normal(size=A.shape);V+=eps*rng.normal(size=V.shape)
        Z+=eps*rng.normal(size=Z.shape)
    else:
        A,V,Z=[rng.normal(size=(3,8))/np.sqrt(8) for _ in range(3)]
    F=rng.normal(size=(3,2))*.5
    A,V,Z,F=prep(A,V,Z,F,osc)
    r,J=eval(A,V,Z,F,env,osc);K=J@J.T
    best=float(np.linalg.norm(r));I=np.eye(len(r));lam=.02*max(np.median(np.diag(K)),0.1)
    for it in range(steps):
        if best<5e-12:break
        for tr in range(5):
            step=-(J.T@np.linalg.solve(K+lam*I,r))
            U,W,D=step[:72].reshape(3,3,8);H=step[72:].reshape(3,2)
            X,Y,Kk,G=prep(A+U,V+W,Z+D,F+H,osc)
            rr=eval(X,Y,Kk,G,env,osc,False);ee=float(np.linalg.norm(rr))
            if ee<best and np.max(np.abs(Kk))<1e6 and np.max(np.abs(G))<1e6:
                A,V,Z,F=X,Y,Kk,G;best=ee
                r,J=eval(A,V,Z,F,env,osc);K=J@J.T
                lam=max(lam*.54,1e-14);break
            lam*=3
        if lam>1e12:break
    return (A,V,Z,F),dict(seed=seed,residual=best,iteration=it+1)

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--trials',type=int,default=80)
    ap.add_argument('--steps',type=int,default=320)
    args=ap.parse_args()
    numerical=np.load("C-FMM-1156-TANGENT-ORBIT-NUMERIC.npz")
    env=setup(numerical["target"],7)
    out=[];t0=time.monotonic()
    for osc in (False,True):
        trials=[];best=float("inf")
        for i in range(args.trials):
            S,r=fit(env,numerical,osc,1159000+10000*osc+i,args.steps)
            trials.append(r)
            if r["residual"]<best:
                best=r["residual"];print(osc,r,round(time.monotonic()-t0,3),flush=True)
                np.savez(f"C-FMM-1159-CYCLIC22-NUMERIC-{osc}.npz",a=S[0],v=S[1],z=S[2],f=S[3],target=numerical["target"])
            if best<5e-12:break
        out.append(dict(osculating=osc,results=trials))
    Path("C-FMM-1159-CYCLIC22-SEARCH.json").write_text(json.dumps(dict(numeric_only=True,results=out),indent=2)+"\n")
if __name__=="__main__":
    main()
