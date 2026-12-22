#!/usr/bin/env python3
"""Check whether label-local rank-one equations linearly force the known curve spans."""
import json
from itertools import combinations,combinations_with_replacement
from pathlib import Path
import numpy as np
from scout_D868_DPS48_wide_space_label_isolation import data,mod
from verify_D866_DPS48_packet_arc_quotient_depth import piv

def main():
    K,base,F=data();p=1009
    info=json.loads(Path('verify-D868-DPS48-wide-space-label-isolation.json').read_text())
    row=base+[r for v in F for r in v]
    B=np.array([row[i]for i in info['ambient_basis_indices']],dtype=np.int64)%p
    gates=np.array([[(v*pow(x['den'],-1,p))%p for v in x['vector']]for x in info['gate_functionals']],dtype=np.int64)
    R=(B[24:]-gates[:,24:].T@B[:24])%p
    qs=piv(B.tolist(),p);inv=mod(B[:,qs]).inv()
    pairs=np.array(list(combinations_with_replacement(range(13),2)));u,v=pairs.T
    results=[]
    for i,k in enumerate(K):
        curve=np.array(F[i],dtype=np.int64)%p
        d=np.array(list(map(int,(mod(curve[:,qs])*inv).entries()))).reshape(len(curve),36)
        new=np.column_stack(((d@gates[i])%p,d[:,24:]))
        m=mod(new);N,nn=m.nullspace();C=np.vstack((B[i],R)).reshape(13,16,16)
        rows=[]
        for a,b in combinations(range(16),2):
            for c,e in combinations(range(16),2):
                x,y,z,t=[C[:,w,q]for w,q in [(a,c),(b,e),(b,c),(a,e)]]
                q=(x[u]*y[v]-z[u]*t[v]+(u!=v)*(y[u]*x[v]-t[u]*z[v]))%p
                if np.any(q):rows.append(q)
        R0=mod(np.array(rows));nx,n=R0.nullspace()
        Z=np.zeros((nn,91),dtype=np.int64)
        for j in range(nn):
            for h in range(13):Z[j,h]=int(N[h,j])
        r=(mod(Z)*nx).rank()
        results.append(dict(slot=k,curve_span=13-nn,rankone_ideal_degree2_rank=91-n,
                            relevant_linear_forms=nn,not_forced_by_minors_rank=r))
        print(results[-1],flush=True)
if __name__=='__main__':main()
