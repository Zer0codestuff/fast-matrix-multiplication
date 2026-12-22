#!/usr/bin/env python3
"""Numerical falsification scout only: corrected rank-two/four-head models."""
import argparse,json
from pathlib import Path
import numpy as np
from scout_C1143_octonion_type2_incident_als import update,evaluate
from verify_C1146_threshold_quaternion_two_pencils import mul2,mul4,qprod

def target(h,extra):
    E=[tuple(int(i==j) for i in range(8)) for j in range(8)]
    p=1009
    res=np.empty((8,8,8),float)
    for i,x in enumerate(E):
        for j,y in enumerate(E):
            z=list((mul2 if h==2 else mul4)(x,y,p,extra))
            if h==4 and extra and i<4 and j<4:
                shift=qprod(y[:4],x[:4],p)
                z[4:]=[(z[4+k]+shift[k])%p for k in range(4)]
            res[i,j]=[q if q<p//2 else q-p for q in z]
    return res

def fit(t,rank,seed,sweeps):
    rng=np.random.default_rng(seed)
    P=(t,t.transpose(1,0,2),t.transpose(2,0,1))
    X=[rng.normal(size=(8,rank)) for _ in range(3)]
    best=float("inf"); Y=None
    for s in range(sweeps):
        for i,j,k in ((0,1,2),(1,0,2),(2,0,1)):
            X[i]=update(P[i],X[j],X[k],False)
        for i in (0,1):
            norms=np.maximum(1e-14,np.linalg.norm(X[i],axis=0))
            X[i]/=norms
            X[2]*=norms
        err=evaluate(t,X)
        if err<best:
            best=err
            Y=[x.copy() for x in X]
        if best<1e-11: break
    return dict(seed=seed,residual=float(best),largest_summand_norm=float(np.linalg.norm(Y[2],axis=0).max())),Y
def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--trials",type=int,default=10)
    parser.add_argument("--steps",type=int,default=800)
    args=parser.parse_args()
    out=[]
    for h,extra,r in ((2,True,17),(2,True,18),(2,False,18),(4,True,17)):
        T=target(h,extra)
        results=[]
        fix=None
        for s in range(args.trials):
            row,Y=fit(T,r,114900+s,args.steps)
            results.append(row)
            if fix is None or row["residual"]<fix[0]["residual"]: fix=(row,Y)
        if fix[0]["residual"]<1e-8:
            np.savez(f"C-FMM-1149-NUMERIC-FIXTURE-h{h}-r{r}-{extra}.npz",a=fix[1][0],b=fix[1][1],c=fix[1][2],target=T)
        out.append(dict(head=h,correction=extra,rank=r,results=results))
        print(h,extra,r,fix[0],flush=True)
    Path("C-FMM-1149-CORRECTED-THRESHOLD-NUMERIC.json").write_text(json.dumps({"numerical_only":True,"tests":out},indent=2)+"\n")
if __name__=="__main__":main()
