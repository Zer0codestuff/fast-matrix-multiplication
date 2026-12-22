#!/usr/bin/env python3
"""Exact maximum of frozen slots of the D858 non-gauge tangent."""
from itertools import product
from pathlib import Path
import numpy as np
from flint import fmpq_mat
import hashlib,json
from verify_D858_fixed_output_dps_tangent import ints
from verify_D823_DPS48_stochastic_rounding_variance import load

def canon(R):
    if not R:return ()
    X,rank=fmpq_mat(len(R),16,[v for r in R for v in r]).rref()
    if rank and all(X[rank-1,j]==0 for j in range(15)):return None
    return tuple(tuple(X[i,j]for j in range(16))for i in range(rank))

def prep():
    r=json.loads(Path('verify-D858-fixed-output-dps-jets.json').read_text())['jet_coefficients']
    z=np.zeros((48,32),dtype=np.int64)
    for i,x in r[0]['entries']:z.reshape(-1)[i]=x
    (U,du),(V,dv),(W,dw)=map(ints,zip(*load()))
    U=U.reshape(48,4,4);V=V.reshape(48,4,4)
    B=[]
    for a,b in list(product(range(4),repeat=2))[:-1]:
        X=np.zeros((4,4),dtype=np.int64);X[a,b]=1
        B.append(np.column_stack(((U@X).reshape(48,16),(-X@V).reshape(48,16))))
    L=np.moveaxis(np.stack(B),0,2);Lam=np.column_stack((U.reshape(48,16),-V.reshape(48,16)))
    out=[]
    for i in range(48):
        p=int(np.flatnonzero(Lam[i])[0]);ell=Lam[i,p]
        A=ell*L[i]-Lam[i,:,None]*L[i,p]
        T=-ell*z[i]+Lam[i]*z[i,p]
        out.append(canon(np.column_stack((A,T)).tolist()))
    return out

def main():
    blocks=prep()
    bad0=[i for i,b in enumerate(blocks)if b is None]
    ids=[i for i,b in enumerate(blocks)if b is not None]
    todo=[()];visited={()};best=0;bestX=();winners=[];edges=0
    ranks={}
    while todo:
        X=todo.pop();old=len(X);keep=[]
        for i in ids:
            Y=canon(X+blocks[i]);edges+=1
            if Y is None:continue
            if Y==X:
                keep.append(i);continue
            if Y not in visited:
                visited.add(Y);todo.append(Y)
        ranks[old]=ranks.get(old,0)+1
        if len(keep)>best:
            best=len(keep);bestX=X;winners=keep
            print('record',best,'seen',len(visited),'rank',old,flush=True)
        if len(visited)>200000:break
    R=dict(single_slot_inconsistent=bad0,states=len(visited),fully_exhausted=not todo,
           state_ranks=ranks,tried_intersections=edges,maximum_frozen=best,
           minimum_moving=48-best if not todo else None,example_frozen_slots=winners,
           example_affine_subspace=[list(map(str,row))for row in bestX])
    d=json.dumps(R,indent=2)+'\n';Path('verify-D862-DPS48-arc-minimal-moving-slots.json').write_text(d)
    print(hashlib.sha256(d.encode()).hexdigest(),json.dumps({k:v for k,v in R.items() if k!='example_affine_subspace'}),flush=True)
if __name__=='__main__':main()
