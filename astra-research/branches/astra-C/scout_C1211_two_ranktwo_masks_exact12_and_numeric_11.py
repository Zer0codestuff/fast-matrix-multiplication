#!/usr/bin/env python3
"""Literal split rank12 and bounded numerical 11/10 perturbations on 4×7×7 opposite trace masks."""
from itertools import product
import argparse,json,time
from pathlib import Path
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo
from scout_C1191_rank_two_mask_adaptive_homotopy import norm,ph,fit


def start():
 M=ModelTwo(C.Field(0),4,10);T=np.asarray(M.native[0],dtype=np.int64);A=[];B=[];D=[]
 P=np.array([[0,0,1],[1,0,1],[0,1,-1]],dtype=np.int64);Q=np.array([[-1,1,0],[1,0,1],[1,0,0]],dtype=np.int64)
 assert np.array_equal(P@Q,np.eye(3,dtype=np.int64)),P@Q
 def cap(Z):
    seen={};
    for i in range(len(Z)):
        q=tuple(int(x) for x in Z[i]);
        if any(q):
            c=next(x for x in q if x);assert c in (-1,1);u=tuple(x//c for x in q);seen.setdefault(u,{})[i]=c
    U=[];V=[]
    for v,z in seen.items():U.append(np.array([z.get(i,0) for i in range(len(Z))]));V.append(v)
    assert len(U)==2 and np.array_equal(np.array(U).T@np.array(V),Z),(Z,seen)
    return U,np.array(V)
 bidx=[M.B.index(z) for z in [(0,0),(0,1),(1,0)]];cidx=[M.C.index(z) for z in [(0,2),(0,3),(1,2)]]
 for i in range(3):
    X=np.einsum('abc,b->ac',T[:,bidx,:],P[:,i],optimize=False);U,V=cap(X)
    v=np.zeros(7,dtype=np.int64);v[bidx]=Q[i];
    for u,w in zip(U,V):A.append(u);B.append(v);D.append(w)
 for i in range(3):
    X=np.einsum('abc,c->ab',T[:,:,cidx],P[:,i],optimize=False);U,V=cap(X)
    v=np.zeros(7,dtype=np.int64);v[cidx]=Q[i]
    for u,w in zip(U,V):A.append(u);B.append(w);D.append(v)
 X=[np.array(s).T for s in (A,B,D)];assert X[0].shape==(4,12) and np.array_equal(ph(X),T)
 return X,T

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--loops',type=int,default=5);a=pa.parse_args()
 X,T=start();Path('C-FMM-1211-WIDTH4-TWO-RANKTWO-SPLIT12.json').write_text(json.dumps(dict(A=X[0].tolist(),B=X[1].tolist(),C=X[2].tolist(),target=T.tolist()),indent=2)+'\n');print('exact12',flush=True)
 out=[];rng=np.random.default_rng(1211);best=10
 for r in (11,10):
    for i in range(12):
        drop=[i] if r==11 else [i,(i+6)%12];I0=[j for j in range(12) if j not in drop]
        for trial in range(a.loops):
            X0=[A[:,I0]+.015*trial*rng.normal(size=(len(A),r)) for A in X];Y=norm(X0);W,e,k=fit(Y,T,400)
            out.append(dict(r=r,removed=drop,trial=trial,residual=e,scale=max(abs(x).max() for x in W))); print(out[-1],flush=True)
            Path('C-FMM-1211-WIP-WIDTH4-TWO-RANKTWO-NUMERIC.json').write_text(json.dumps(out,indent=2)+'\n')
            if e<best:best=e;np.savez('C-FMM-1211-WIP-BEST-MASKED.npz',A=W[0],B=W[1],C=W[2],residual=e)
            if e<1e-10:raise SystemExit
