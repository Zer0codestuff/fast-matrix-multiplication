#!/usr/bin/env python3
"""Cyclic-seven or Frobenius-21 orbit charts, fixed part eliminated."""
from pathlib import Path
import argparse, itertools, json, time
import numpy as np
from scout_C1152_jain25_remove_one import data
from scout_C1154_octonion_cyclic7 import order7,fix_scale


def setup(T,group):
    S=set(itertools.product(range(8),repeat=3))
    orbs=[]
    sc=[1] if group==7 else [1,2,4]
    def f(i,a,b):return ((a*(i-1)+b)%7+1) if i else 0
    for a,b in itertools.product(sc,range(7)):
        p=[f(i,a,b) for i in range(8)]
        assert np.array_equal(T,T[np.ix_(p,p,p)])
    while S:
        so=min(S)
        orb=[tuple(f(i,a,b) for i in so) for a,b in itertools.product(sc,range(7))]
        S.difference_update(orb)
        orbs.append(orb)
    arr=np.array(orbs,dtype=np.int64)
    dim=74 if group==7 else 30
    assert arr.shape==(dim,group,3)
    reps=arr[:,0,:]
    mult=np.array([len(set(orb)) for orb in orbs])**.5
    tgt=T[tuple(reps.T)]*mult
    inv=np.array([[float(z==0),float(z>0)/np.sqrt(7)] for z in range(8)])
    bases=[inv[ids] for ids in reps.T]
    fixed=np.einsum("ni,nj,nk->nijk",*bases).reshape(dim,8)*mult[:,None]
    assert np.linalg.norm(fixed.T@fixed-np.eye(8))<1e-12
    Q,_=np.linalg.qr(fixed,mode='complete')
    return arr,mult,tgt,Q[:,8:].T,fixed,np.eye(8)


def predict(X,env,return_jac=True,raw=False):
    arr,mul,tgt,proj,fixed,E=env
    out=np.zeros(len(tgt))
    cols=[]
    for q in range(len(X)):
        a,b,c=(X[q,j,arr[:,:,j]] for j in range(3))
        out+=(a*b*c).sum(axis=1)
        if return_jac:
            cols.extend([
                np.einsum('iju,ij,ij->iu',E[arr[:,:,0]],b,c,optimize=False),
                np.einsum('iju,ij,ij->iu',E[arr[:,:,1]],a,c,optimize=False),
                np.einsum('iju,ij,ij->iu',E[arr[:,:,2]],a,b,optimize=False),
            ])
    rr=out*mul-tgt
    if raw:return rr
    rr=proj@rr
    if not return_jac:return rr
    return rr,proj@(np.concatenate(cols,axis=1)*mul[:,None])


def fit(env,n,seed,steps,start=None):
    rng=np.random.default_rng(seed)
    X=fix_scale(rng.normal(size=(n,3,8))/np.sqrt(8)) if start is None else fix_scale(start.copy())
    res,J=predict(X,env)
    K=J@J.T
    best=float(np.linalg.norm(res))
    lam=.03*max(np.median(np.diag(K)),0.1)
    I=np.eye(len(res))
    for it in range(steps):
        if best<3e-13:break
        for tr in range(5):
            w=np.linalg.solve(K+lam*I,res)
            dX=-(J.T@w)
            A=fix_scale(X+dX.reshape(n,3,8))
            r=predict(A,env,False)
            err=np.linalg.norm(r)
            if err<best and np.max(np.abs(A))<1e5:
                X,best=A,float(err)
                res,J=predict(X,env)
                K=J@J.T
                lam=max(lam*.54,1e-17)
                break
            lam*=3
        if lam>1e12: break
    lo=float(np.sqrt(max(np.linalg.eigvalsh(K)[0],0)))
    amp=float(np.linalg.norm(X,axis=2).prod(axis=1).max())
    C=-env[4].T@predict(X,env,False,True)
    return X,C.reshape(2,2,2),dict(seed=seed,residual=best,iteration=it+1,min_singular=lo,max_norm=amp)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--trials",type=int,default=200)
    parser.add_argument("--steps",type=int,default=360)
    parser.add_argument("--groups",default="21,7")
    args=parser.parse_args()
    X,T=data(); TT,ids,sgns=order7(T)
    t0=time.monotonic(); out=[]
    for group in map(int,args.groups.split(',')):
        env=setup(TT,group)
        n=21//group
        runs=[];inc=float("inf")
        for i in range(args.trials):
            X,C,r=fit(env,n,1155000+10000*group+i,args.steps)
            runs.append(r)
            if r["residual"]<inc:
                inc=r["residual"]
                print(group,r,round(time.monotonic()-t0,3),flush=True)
                np.savez(f"C-FMM-1155-PROJECTED-NUMERIC-g{group}.npz",orbits=X,fixed_tensor=C,target=TT,ids=ids,signs=sgns)
            if inc<3e-13 and r["min_singular"]>1e-7:break
        out.append(dict(group=group,results=runs))
    Path("C-FMM-1155-OCTONION-ORBITS-PROJECTED-NUMERIC.json").write_text(json.dumps(dict(numeric_only=True,
        old_coords_in_new_order=ids,signs=sgns,results=out),indent=2)+"\n")
if __name__=="__main__":
    main()
