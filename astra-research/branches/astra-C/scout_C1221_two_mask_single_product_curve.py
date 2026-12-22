#!/usr/bin/env python3
"""Try a single monomial coordinate encoding with sparse-in-degree coefficient extraction."""
from itertools import product
import json
from pathlib import Path
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo, C
M=ModelTwo(C.Field(0),4,10)
target={(i,j,k):f for i,j,k,f in M.T}
D=M.dims
q={coord:i for i,coord in enumerate(M.triples)}
found=[];minghost=196;profile=None
for u,v,s in product(range(-25,26),range(-25,26),range(-60,61)):
    U=[0,u];V=[0,v];W=[0,v,s,s-u]
    A=[U[i]+V[k] for i,k in M.A]
    B=[W[j]-V[k] for k,j in M.B]
    H=[-U[i]-W[j] for i,j in M.C]
    if len(set(A))!=4 or len(set(B))!=7 or len(set(H))!=7:continue
    sums={A[i]+B[j]+H[k] for i,j,k in M.triples}
    deg=sorted(x for x in sums if x<=0);q0=-min(sums)
    pass0=[(i,j,k) for i,j,k in M.triples if A[i]+B[j]+H[k]==0]
    assert set(target).issubset(pass0)
    if len(pass0)<min_ if False else len(pass0)<min_ghost if False else False: pass
    if len(pass0)<min_ghost if False else False:pass
    if len(pass0)<minghost:
        minghost=len(pass0)
    if len(pass0)!=len(target):continue
    count=len(deg)
    found.append((count,q0,(u,v,s),deg))
found.sort()
print(len(found),minghost,found[:8])
Path('C-FMM-1221-WIDTH4-SINGLE-PRODUCT-MONOMIAL-SCOUT.json').write_text(json.dumps(dict(profile_min=minghost,matches=len(found),top=found[:30]),indent=2)+'\n')
