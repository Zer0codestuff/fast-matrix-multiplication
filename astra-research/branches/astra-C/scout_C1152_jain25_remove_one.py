#!/usr/bin/env python3
"""Read only pinned public seed CSV; numerical rank-24 scout, no certification."""
from pathlib import Path
import argparse, json, time, hashlib
import numpy as np


def data():
    source=Path('octonion-jain25-pinned')
    X=[np.loadtxt(source/f'{key}.csv',delimiter=',') for key in 'ABC']
    seed=np.einsum('ir,jr,kr->ijk',*X,optimize=True)
    T=np.rint(seed).astype(np.int16)
    assert np.linalg.norm(seed-T)<1e-12
    assert np.all((T!=0).sum(axis=2)==1)
    assert np.array_equal(T[0],np.eye(8)) and np.array_equal(T[:,0,:],np.eye(8))
    for k in range(8):
        for l in range(8):
            assert np.array_equal(T[k].T@T[l]+T[l].T@T[k],2*(k==l)*np.eye(8))
    return X,T


def balance(xs):
    n=np.vstack([np.linalg.norm(X,axis=0) for X in xs])
    n=np.maximum(n,1e-150)
    gamma=np.exp(np.log(n).mean(axis=0))
    return [x*(gamma/n_i) for x,n_i in zip(xs,n)]


def Brent(xs):
    return np.einsum('ir,jr,kr->ijk',*xs,optimize=True).reshape(512)


def jac(xs):
    A,B,C=xs
    E=np.eye(8)
    return np.concatenate((
        np.einsum('ip,jr,kr->ijkpr',E,B,C,optimize=False).reshape(512,-1),
        np.einsum('ir,jp,kr->ijkpr',A,E,C,optimize=False).reshape(512,-1),
        np.einsum('ir,jr,kp->ijkpr',A,B,E,optimize=False).reshape(512,-1)),axis=1)


def fit(x0,target,loops):
    xs=balance(x0)
    t=target.reshape(512)
    I=np.eye(512)
    err=Brent(xs)-t
    j=jac(xs); k=j@j.T
    lam=1e-3*max(np.median(np.diag(k)),1)
    tries=0
    best=float(np.linalg.norm(err))
    for i in range(loops):
        if best<1e-11: break
        for a in range(4):
            step=-(j.T@np.linalg.solve(k+lam*I,err))
            split=np.split(step,3)
            ys=balance([x+dx.reshape(x.shape) for x,dx in zip(xs,split)])
            new_err=Brent(ys)-t
            new=float(np.linalg.norm(new_err))
            tries+=1
            if new<best and np.max(np.abs(np.stack(ys)))<1e6:
                best=new
                xs=ys
                err=new_err
                lam=max(lam*.56,1e-12)
                j=jac(xs); k=j@j.T
                break
            lam*=3
        if lam>1e12: break
    Gram=np.linalg.eigvalsh(k)
    return xs,dict(iteration=i+1,tries=tries,residual=best,
                   jacobian_min_singular=float(np.sqrt(max(0,Gram[0]))),
                   max_summand_norm=float(np.prod(np.vstack([np.linalg.norm(X,axis=0) for X in xs]),axis=0).max()))


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--loops',type=int,default=125)
    parser.add_argument('--max-slots',type=int,default=25)
    args=parser.parse_args()
    X,T=data()
    start=time.monotonic()
    out=[]
    order=np.argsort(np.prod(np.array([np.linalg.norm(x,axis=0) for x in X]),axis=0))
    for slot in order[:args.max_slots]:
        Y=[np.delete(x,int(slot),axis=1) for x in X]
        best,result=fit(Y,T,args.loops)
        result['removed']=int(slot)
        result['elapsed']=round(time.monotonic()-start,3)
        out.append(result)
        print(result,flush=True)
        if result['residual']<1e-9:
            np.savez(f"C-FMM-1152-NUMERIC-R24-remove-{slot}.npz",a=best[0],b=best[1],c=best[2],target=T)
    src=Path('octonion-jain25-pinned')
    hashinfo={s:hashlib.sha256((src/f'{s}.csv').read_bytes()).hexdigest() for s in 'ABC'}
    Path("C-FMM-1152-JAIN25-REMOVE-ONE-NUMERIC.json").write_text(json.dumps(dict(
       numerical_only=True,repo='hxrdxkxvxd/octonion-rank',public_seed='816a01e16acb5849ba5ad9858e80cbb5a39b967d',
       sha256=hashinfo, results=out),indent=2)+"\n")
if __name__=="__main__":
    main()
