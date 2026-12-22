#!/usr/bin/env python3
"""Cyclic-seven equivariant octonion rank search; numerical only until certified."""
import argparse, itertools, json, time
from pathlib import Path
import numpy as np
from scout_C1152_jain25_remove_one import data


def order7(T):
    assert np.array_equal(np.argmax(abs(T),axis=2),np.arange(8)[:,None]^np.arange(8)[None,:])
    p=np.array([(2*i)^ (11 if 2*i>=8 else 0) for i in range(8)])
    Ok=None
    for ss in itertools.product((1,-1),repeat=7):
        S=np.array((1,)+ss)
        if np.array_equal(T[np.ix_(p,p,p)], T*S[:,None,None]*S[None,:,None]*S[None,None,:]):
            Ok=S
            break
    assert Ok is not None
    ids=[0];sgns=[1];i=1;q=1
    for _ in range(7):
        ids.append(i);sgns.append(q)
        q*=int(Ok[i]);i=int(p[i])
    assert i==q==1 and len(set(ids))==8
    s=np.array(sgns)
    target=T[np.ix_(ids,ids,ids)]*s[:,None,None]*s[None,:,None]*s[None,None,:]
    check=np.array([0,2,3,4,5,6,7,1])
    assert np.array_equal(target,target[np.ix_(check,check,check)])
    return target,ids,sgns


def geom(T):
    S=set(itertools.product(range(8),repeat=3))
    orbs=[]
    perm=lambda i,d: ((i-1+d)%7+1) if i else 0
    while S:
        so=min(S)
        orb=[tuple(perm(i,d) for i in so) for d in range(7)]
        S.difference_update(orb)
        orbs.append(orb)
    arr=np.array(orbs,dtype=np.int64)
    assert arr.shape==(74,7,3)
    reps=arr[:,0,:]
    mult=np.array([len(set(orb)) for orb in orbs])**.5
    tgt=T[tuple(reps.T)]*mult
    inv=np.array([[float(z==0),float(z>0)/np.sqrt(7)] for z in range(8)])
    E=np.eye(8)
    return arr,mult,tgt,inv,E


def fix_scale(W):
    n=np.maximum(np.linalg.norm(W,axis=2),1e-120)
    g=np.exp(np.log(n).mean(axis=1))
    return W*(g[:,None]/n)[:,:,None]


def eval_parts(X,Y,env,jac=True):
    ids,mul,tgt,inv,E=env
    out=np.zeros(74)
    jac_order=[]
    for q,Xq in enumerate(X):
        ar,br,cr=(Xq[i,ids[:,:,i]] for i in range(3))
        out+=(ar*br*cr).sum(axis=1)
        if jac:
            jac_order.extend([
                np.einsum('iju,ij,ij->iu',E[ids[:,:,0]],br,cr,optimize=False),
                np.einsum('iju,ij,ij->iu',E[ids[:,:,1]],ar,cr,optimize=False),
                np.einsum('iju,ij,ij->iu',E[ids[:,:,2]],ar,br,optimize=False),
            ])
    bases=[inv[ids[:,0,i],:] for i in range(3)]
    for Yq in Y:
        ar,br,cr=(bases[i]@Yq[i] for i in range(3))
        out+=ar*br*cr
        if jac:
            jac_order.extend([br[:,None]*cr[:,None]*bases[0],
                              ar[:,None]*cr[:,None]*bases[1],
                              ar[:,None]*br[:,None]*bases[2]])
    res=out*mul-tgt
    if not jac: return res
    J=np.concatenate(jac_order,axis=1)*mul[:,None]
    return res,J


def fit(env,n,f,seed,steps):
    rng=np.random.default_rng(seed)
    X,Y=[fix_scale(rng.normal(size=(k,3,l))/np.sqrt(l)) for k,l in ((n,8),(f,2))]
    X*=1.1;Y*=1.1
    res,J=eval_parts(X,Y,env)
    K=J@J.T
    best=float(np.linalg.norm(res))
    lam=.03*max(np.median(np.diag(K)),1.)
    I=np.eye(74)
    for it in range(steps):
        if best<2e-12:break
        for tr in range(4):
            w=np.linalg.solve(K+lam*I,res)
            dX,dY=np.split(-(J.T@w),[24*n])
            A=fix_scale(X+dX.reshape(n,3,8));B=fix_scale(Y+dY.reshape(f,3,2))
            r=eval_parts(A,B,env,False)
            err=np.linalg.norm(r)
            if err<best and np.max(np.abs(A))<1e5 and np.max(np.abs(B))<1e5:
                X,Y,best=A,B,float(err)
                res,J=eval_parts(X,Y,env)
                K=J@J.T
                lam=max(lam*.53,1e-14)
                break
            lam*=3
        if lam>1e12: break
    lo=float(np.sqrt(max(np.linalg.eigvalsh(K)[0],0)))
    amp=max(float(np.linalg.norm(W,axis=2).prod(axis=1).max()) for W in (X,Y))
    return X,Y,dict(seed=seed,residual=best,iteration=it+1,min_singular=lo,max_norm=amp)


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--trials",type=int,default=80)
    parser.add_argument("--steps",type=int,default=250)
    parser.add_argument("--fix",default="4,3,2")
    args=parser.parse_args()
    X,T=data(); TT,ids,sgns=order7(T);env=geom(TT)
    print("order7",ids,sgns,flush=True)
    t0=time.monotonic(); out=[]
    for f in map(int,args.fix.split(',')):
        runs=[]
        inc=float("inf")
        for i in range(args.trials):
            X,Y,r=fit(env,3,f,1154000+10000*f+i,args.steps)
            runs.append(r)
            if r["residual"]<inc:
                inc=r["residual"]
                print(21+f,r,round(time.monotonic()-t0,3),flush=True)
                if inc<1e-7:
                    np.savez(f"C-FMM-1154-CYCLIC-NUMERIC-r{21+f}.npz",orbits=X,fixed=Y,target=TT,ids=ids,signs=sgns)
            if inc<2e-12 and r["min_singular"]>1e-6:break
        out.append(dict(rank=21+f,results=runs))
    Path("C-FMM-1154-OCTONION-CYCLIC7-NUMERIC.json").write_text(json.dumps(dict(numeric_only=True,
        old_coords_in_new_order=ids,signs=sgns,results=out),indent=2)+"\n")
if __name__=="__main__":
    main()
