#!/usr/bin/env python3
"""Degree (2,1,1)/(1,2,1)/(1,1,2) necessary flag sizes for lifted width4 trace-mask envelopes."""
from collections import defaultdict, Counter
from itertools import product,combinations
from pathlib import Path
import argparse,json
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from verify_C1201_trace_mask_weight_block_acceleration import rrefN
from scout_C1202_trace_mask_generic_width_borel import Model
from scout_C1203_trace_mask_sparse_weight_engine import dual_patterns,prepare,wk


def nullM(M,p):
 R=rrefN(M,p);d=M.shape[1];ps=[int(np.flatnonzero(row)[0]) for row in R];free=sorted(set(range(d))-set(ps));
 N=np.zeros((len(free),d),dtype=np.int64)
 if free:
    N[np.arange(len(free)),free]=1;N[:,ps]=-R[:,free].T%p
 return N

def prol(E,ww,M,ax,p):
 n=M.dims[ax];x,y=((ax+1)%3,(ax+2)%3);d2=M.dims[x]*M.dims[y];
 Q=np.asarray(E,dtype=np.int64).reshape(-1,*M.dims).transpose(0,1+ax,1+x,1+y).reshape(len(E),n,d2)
 tt=defaultdict(list)
 for i,a in enumerate(M.W[ax]):
    for k,b in enumerate(ww):tt[wk(a,b)].append((i,k))
 ans=0;inds=list(combinations(range(n),2));J={v:j for j,v in enumerate(inds)}
 for w,S in tt.items():
    A=np.zeros((len(S),len(inds),d2),dtype=np.int64)
    for i,(l,k) in enumerate(S):
        for c in range(n):
            if c==l:continue
            j=J[tuple(sorted((l,c)))];A[i,j]=Q[k,c] if l<c else -Q[k,c]
    A=A.reshape(len(S),-1);A=A[:,(A!=0).any(axis=0)];ans+=len(S)-C.rank_mod(A,p) if A.size else len(S)
 return ans

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--width',type=int,default=4);pa.add_argument('--r',type=int,default=11);pa.add_argument('--p',type=int,default=0);a=pa.parse_args()
 F=C.Field(a.p);M=Model(F,a.width,a.r);r=a.r;q=F.p or 1009
 S=[M.envelopes(*s) for s in C.PAIRS];LL=[v[0] for v in S];
 R1,R2=[dual_patterns(M,z,s,q) for z,s in zip(LL[1:],C.PAIRS[1:])];out=[];tab=[]
 data=json.loads(Path(f'C-FMM-1204-WIDTH{a.width}-PAIR-CAPS-R{r}-CHAR{a.p}.json').read_text())['surviving'];by=defaultdict(list)
 for z in data:by[z['i']].append(z)
 for i,rec in sorted(by.items()):
    A=LL[0][i];B=M.startAB(A['basis']);BM=np.array([[C.mod(x,q) for x in R] for R in B],dtype=np.int64).T;I={}
    for j,u in enumerate(B):
        wt={M.weight(x) for x,z in zip(M.triples,u) if z};assert len(wt)==1;I.setdefault(wt.pop(),[]).append(j)
    n=list(map(len,I.values()));a0,AX=prepare(M,BM,I,R1,q); b0,BX=prepare(M,BM,I,R2,q);cache={};out0=len(out)
    for z in rec:
        j=z['j'];k=z['k'];E=[];ww=[];
        for l,(w,S) in enumerate(I.items()):
            x,y=int(a0[j,l]),int(b0[k,l]);u=(l,x,y)
            if u not in cache:cache[u]=nullM(np.concatenate([AX[l][x],BX[l][y]],axis=0),q)@BM[:,S].T%q
            N=cache[u];E.extend(N);ww.extend([w]*len(N))
        ps=[]
        for ax in range(3):
            ps.append(prol(E,ww,M,ax,q))
            if ps[-1]<r:break
        if min(ps)>=r:out.append(dict(case=z,dim=len(E),prolongations=ps))
    tab.append(dict(i=i,entered=len(rec),surviving=len(out)-out0));print(tab[-1],len(out),flush=True)
 Path(f'C-FMM-1206-WIDTH{a.width}-PROLONGATION-R{r}-CHAR{a.p}.json').write_text(json.dumps(dict(width=a.width,r=r,p=a.p,stats=tab,survivors=out),indent=2)+'\n')
