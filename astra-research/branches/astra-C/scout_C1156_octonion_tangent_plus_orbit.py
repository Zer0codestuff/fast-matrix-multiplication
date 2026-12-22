#!/usr/bin/env python3
"""Cyclic-seven tangent to one orbit seed plus one finite orbit."""
from pathlib import Path
import argparse, json, time
import numpy as np
from scout_C1155_octonion_orbit_projected import setup,predict,fix_scale


def eval_parts(A,V,Z,env,jac=True,raw=False):
    arr,mul,tgt,proj,fixed,E=env
    aa,bb,cc=[A[j,arr[:,:,j]] for j in range(3)]
    ua,vb,wc=[V[j,arr[:,:,j]] for j in range(3)]
    ra,sb,tc=[Z[j,arr[:,:,j]] for j in range(3)]
    out=(ua*bb*cc+aa*vb*cc+aa*bb*wc+ra*sb*tc).sum(axis=1)
    rr=out*mul-tgt
    if raw:return rr
    rr=proj@rr
    if not jac:return rr
    def ph(j,b,c):
        return np.einsum('iju,ij,ij->iu',E[arr[:,:,j]],b,c,optimize=False)
    J=np.concatenate([ph(0,vb,cc)+ph(0,bb,wc),ph(1,ua,cc)+ph(1,aa,wc),ph(2,ua,bb)+ph(2,aa,vb),
                      ph(0,bb,cc),ph(1,aa,cc),ph(2,aa,bb),
                      ph(0,sb,tc),ph(1,ra,tc),ph(2,ra,sb)],axis=1)
    return rr,proj@(J*mul[:,None])


def prep(A,V,Z):
    ns=np.maximum(np.linalg.norm(A,axis=1),1e-12)
    alpha=1/ns
    base=A*alpha[:,None]
    der=V*alpha[:,None]/np.prod(alpha)
    # Remove tangential derivative gauge (individual radial coefficients summing to zero).
    u=np.sum(base*der,axis=1);der+=(np.mean(u)-u)[:,None]*base
    return base,der,fix_scale(Z[None])[0]


def fit(env,A,V,Z,steps):
    A,V,Z=prep(A,V,Z)
    res,J=eval_parts(A,V,Z,env);K=J@J.T
    best=float(np.linalg.norm(res))
    lam=1e-3*max(np.median(np.diag(K)),0.001)
    I=np.eye(len(res))
    for it in range(steps):
        if best<5e-14:break
        for tr in range(6):
            w=np.linalg.solve(K+lam*I,res)
            dX=-(J.T@w).reshape(3,3,8)
            B,U,R=prep(A+dX[0],V+dX[1],Z+dX[2])
            r=eval_parts(B,U,R,env,False)
            err=np.linalg.norm(r)
            if err<best and np.max(np.abs(U))<1e6:
                A,V,Z,best=B,U,R,float(err)
                res,J=eval_parts(A,V,Z,env);K=J@J.T
                lam=max(lam*.54,1e-16)
                break
            lam*=3
        if lam>1e10:break
    e=np.linalg.svd(J,compute_uv=False)
    info=dict(residual=best,iteration=it+1,min5=e[-5:].tolist(),
              max_derivative=float(np.max(abs(V))),amp=float(np.linalg.norm(Z,axis=1).prod()))
    F=(-env[4].T@eval_parts(A,V,Z,env,False,True)).reshape(2,2,2)
    return A,V,Z,F,info


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--steps",type=int,default=600)
    args=parser.parse_args()
    X=np.load("C-FMM-1155-PROJECTED-NUMERIC-g7.npz")
    T=X["target"];env=setup(T,7)
    seeds=X["orbits"]; order=np.argsort(np.linalg.norm(seeds,axis=2).prod(axis=1))
    C=seeds[order[0]];A=seeds[order[2]];B=seeds[order[1]]
    # Align the second divergent orbit by 7 shifts and even-or-odd sign flips.
    best=(np.inf,None,None,None)
    for k in range(7):
        B0=B.copy();B0[:,1:]=np.roll(B0[:,1:],k,axis=1)
        for mask in range(8):
            signs=np.array([(-1)**((mask>>j)&1) for j in range(3)])
            Bt=B0*signs[:,None]
            d=np.linalg.norm(A/np.linalg.norm(A,axis=1)[:,None]-Bt/np.linalg.norm(Bt,axis=1)[:,None])
            if d<best[0]:best=(d,Bt,k,signs)
    print("align",best[0],best[2],best[3].tolist(),flush=True)
    opt=None
    for j in range(-2,3):
        K=best[1];m=(A+K)/2;dv=(A-K)/2
        if best[3].prod()!=-1:
            raise RuntimeError("The nearest two seeds did not cancel.")
        gamma=float(np.exp(np.log(np.linalg.norm(m,axis=1)).mean()))
        A0=m/gamma;V0=dv*2*gamma**2
        rng=np.random.default_rng(1156000+j)
        if j: A0+=abs(j)*.005*rng.normal(size=A0.shape)
        a,v,z,f,info=fit(env,A0,V0,C,args.steps)
        print(j,info,flush=True)
        if opt is None or info["residual"]<opt:
            opt=info["residual"]
            np.savez("C-FMM-1156-TANGENT-ORBIT-NUMERIC.npz",base=a,derivative=v,finite=z,fixed=f,target=T,ids=X['ids'],signs=X['signs'])
            Path("C-FMM-1156-TANGENT-ORBIT-NUMERIC.json").write_text(json.dumps(info,indent=2)+"\n")
if __name__=="__main__":
    main()
