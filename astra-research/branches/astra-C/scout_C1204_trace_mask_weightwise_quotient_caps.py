#!/usr/bin/env python3
"""Refine relaxed Borel envelopes by true dimensions of each pair-weight quotient footprint."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import argparse,json
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from verify_C1201_trace_mask_weight_block_acceleration import rrefN
from scout_C1202_trace_mask_generic_width_borel import Model
from scout_C1203_trace_mask_sparse_weight_engine import pairgroups,dual_patterns,prepare


def quotient_maps(M,mat,I,q):
 J={v:i for i,v in enumerate(M.triples)};T=M.T;d=M.dims;out={w:[] for w in I}
 for ip,(i,j) in enumerate(C.PAIRS):
    k=3-i-j;P,W,G=pairgroups(M,(i,j));R={}
    for w,S in G.items():
        rows=[[sum(z[-1] for z in T if z[i]==P[h][0] and z[j]==P[h][1] and z[k]==v) for h in S] for v in range(d[k])]
        R[w]=np.array(M.F.null(rows,len(S)),dtype=object).reshape(-1,len(S));R[w]=np.array([[C.mod(x,q) for x in u] for u in R[w]],dtype=np.int64).reshape(-1,len(S))
    for w,inds in I.items():
        for b,v in enumerate(M.W[k]):
            z=tuple(x-y for x,y in zip(w,v))
            if z not in G or not len(R[z]):continue
            row=[]
            for h in G[z]:
                x=[0]*3;x[i],x[j]=P[h];x[k]=b;row.append(J[tuple(x)])
            P0=R[z]@mat[np.ix_(row,inds)]%q
            if P0.any():out[w].append((ip,z,P0))
 return list(out.values())

def test(M,r):
 F=M.F;q=F.p or 1009;S=[M.envelopes(*s) for s in C.PAIRS];LL=[v[0] for v in S]
 print('dims',M.dims,'floor candidate',r,'characteristic',F.p,'envelopes',[len(z) for z in LL],flush=True)
 R1,R2=[dual_patterns(M,z,s,q) for z,s in zip(LL[1:],C.PAIRS[1:])];out=[];tab=[]
 for i,A in enumerate(LL[0]):
    B=M.startAB(A['basis']);BM=np.array([[C.mod(x,q) for x in R] for R in B],dtype=np.int64).T;I={}
    for j,u in enumerate(B):
        wt={M.weight(x) for x,z in zip(M.triples,u) if z};assert len(wt)==1;I.setdefault(wt.pop(),[]).append(j)
    Q=quotient_maps(M,BM,I,q); n=list(map(len,I.values()));a,AX=prepare(M,BM,I,R1,q); b,BX=prepare(M,BM,I,R2,q)
    tab0=[];memo={}
    for l in range(len(n)):
        tab0.append([ [ n[l]-C.rank_mod(np.concatenate([P,Q],axis=0),q) for Q in BX[l]] for P in AX[l]])
    T=np.zeros((len(a),len(b)),dtype=np.uint16)
    for l in range(len(n)):
        K=np.array(tab0[l],dtype=np.uint16);T+=K[a[:,l,None],b[None,:,l]]
    for j,k in np.argwhere(T>=r):
        U=[A['alloc'],LL[1][j]['alloc'],LL[2][k]['alloc']];up=0;ws=[]
        for l in range(len(n)):
            x=int(a[j,l]);y=int(b[k,l]);d=tab0[l][x][y]
            if d:
                kk=(l,x,y)
                if kk not in memo:
                    Z=np.concatenate([AX[l][x],BX[l][y]],axis=0);
                    memo[kk]=[n[l]-C.rank_mod(np.concatenate([Z,G],axis=0),q) for ip,z,G in Q[l]]
                d=min([d]+[b+U[ip].get(z,0) for b,(ip,z,G) in zip(memo[kk],Q[l])]);
            up+=d;ws.append(d)
        if up>=r:out.append(dict(i=i,j=int(j),k=int(k),dim=int(T[j,k]),weight_cap=up,weights=ws))
    tab.append(dict(i=i,max=int(T.max()),unrefined=int((T>=r).sum()),refined=len(out)));print(tab[-1],flush=True)
 return dict(dims=M.dims,r=r,characteristic=F.p,stats=tab,surviving=out)

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=0);pa.add_argument('--width',type=int,default=4);pa.add_argument('--r',type=int,default=11);a=pa.parse_args()
 F=C.Field(a.p);M=(C.Model(F) if a.width==3 and a.r==8 else Model(F,a.width,a.r));Z=test(M,a.r)
 Path(f'C-FMM-1204-WIDTH{a.width}-PAIR-CAPS-R{a.r}-CHAR{a.p}.json').write_text(json.dumps(Z,indent=2)+'\n')
