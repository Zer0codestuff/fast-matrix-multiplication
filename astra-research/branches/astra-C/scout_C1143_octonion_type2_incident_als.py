#!/usr/bin/env python3
"""Fast numerical falsification only; CP-ALS cannot certify an exact witness."""
import argparse
import json
from pathlib import Path
import numpy as np


def multiplication(kind):
    # (unit, three x's, three u's, socle)
    m=np.zeros((8,8,8),dtype=np.int16)
    for i in range(8):
        m[0,i,i]=m[i,0,i]=1
    for i in range(3):
        m[4+i,1+i,7]=1
        m[1+i,4+i,7]=-1
        if kind == 2:
            j=1+(i+1)%3
            k=1+(i+2)%3
            m[j,k,4+i]=1
            m[k,j,4+i]=-1
    return m


def target(kind):
    m=multiplication(kind)
    arr=np.einsum("iju,uk->ijk",m,m[:,:,7],optimize=True)
    corners=np.zeros((8,8),dtype=np.int16)
    corners[0,0]=1
    for axis in range(3):
        assert np.array_equal(np.take(arr,7,axis=axis),corners)
    assert np.einsum("ijk,ijk->",arr,arr)==(27 if kind==2 else 21)
    return arr


def update(t, left, right, restricted):
    D=np.einsum("ir,jr->ijr",left,right,optimize=False).reshape(64,-1)
    # Least squares per physical slice; in the fully incident chart input z
    # rows are fixed to one. The unrestricted C_z row records weights.
    mat=t.reshape(8,64).T
    if restricted:
        out=np.vstack((np.linalg.lstsq(D,mat[:,:7],rcond=2e-13)[0].T, np.ones((1,D.shape[1]))))
        assert np.all(out[7]==1)
    else:
        out=np.linalg.lstsq(D,mat,rcond=2e-13)[0].T
    return out


def evaluate(t, factors):
    A,B,C=factors
    return np.linalg.norm(np.einsum("ir,jr,kr->ijk", A,B,C,optimize=True)-t)


def run(kind,rank,seed,steps,incident,offset=False):
    rng=np.random.default_rng(seed)
    t=target(kind).astype(float)
    perms=[t,t.transpose(1,0,2),t.transpose(2,0,1)]
    factors=[rng.normal(size=(8,rank)) for _ in range(3)]
    if incident:
        factors[0][7]=factors[1][7]=1
    best=float("inf")
    best_factors=None
    for s in range(steps):
        for i,j,k in ((0,1,2),(1,0,2),(2,0,1)):
            factors[i]=update(perms[i],factors[j],factors[k],incident and i!=2)
        if not incident:
            for i in (0,1):
                scale=np.maximum(1e-16,np.linalg.norm(factors[i],axis=0))
                factors[i]/=scale
                factors[2]*=scale
        err=evaluate(t,factors)
        if err<best:
            best=err
            best_factors=[v.copy() for v in factors]
        if best<5e-13:
            break
    A,B,C=best_factors
    scale=np.linalg.norm(A,axis=0)*np.linalg.norm(B,axis=0)*np.linalg.norm(C,axis=0)
    inc=np.minimum.reduce([np.abs(f[7])/np.maximum(np.linalg.norm(f,axis=0),1e-100) for f in (A,B,C)])
    return dict(kind=kind,rank=rank,seed=seed,incident=incident,sweeps=s+1,best_residual=float(best),
                max_summand_norm=float(max(scale)),min_relative_socle=float(min(inc))),best_factors


def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--steps",type=int,default=300)
    parser.add_argument("--trials",type=int,default=10)
    parser.add_argument("--out",type=Path,default=Path("C-FMM-1143-OCTONION-TYPE-II-NUMERICAL-ALS.json"))
    args=parser.parse_args()
    log=[]
    for kind,rank,inc in ((2,17,True),(2,17,False),(2,18,True),(1,17,True)):
        vals=[]
        best=None
        for seed in range(args.trials):
            row,F=run(kind,rank,114300+seed,args.steps,inc)
            vals.append(row)
            if best is None or row["best_residual"]<best[0]["best_residual"]:
                best=(row,F)
        log.extend(vals)
        print(best[0],flush=True)
        if best[0]["best_residual"]<1e-8:
            p=args.out.with_name(f"C-FMM-1143-NUMERIC-FIXTURE-k{kind}-r{rank}-{inc}.npz")
            np.savez(p,A=best[1][0],B=best[1][1],C=best[1][2],target=target(kind))
    args.out.write_text(json.dumps({"numerical_only":True,"trials":log},indent=2)+"\n")
if __name__=="__main__":
    main()
