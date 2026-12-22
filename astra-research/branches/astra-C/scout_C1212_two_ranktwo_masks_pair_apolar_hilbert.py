#!/usr/bin/env python3
"""Necessary pair-degree Hilbert dimensions of the exact/enlarged width4 trace mask frontier."""
from collections import defaultdict, Counter
from itertools import product,combinations_with_replacement
from pathlib import Path
import argparse,json,math
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from scout_C1202_trace_mask_generic_width_borel import Model
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo
from scout_C1203_trace_mask_sparse_weight_engine import pairgroups

def series(M,side,L,N,p):
 i,j=side;dd=M.dims;A=M.F.null(L,dd[i]*dd[j]);J=np.array([[C.mod(x,p) for x in z] for z in A],dtype=np.int64).reshape(-1,dd[i],dd[j]);out=[]
 for m in (0,1):
    B=J if not m else J.transpose(0,2,1);u,v=B.shape[1:];
    for e in range(2,N+1):
        mon1=list(combinations_with_replacement(range(u),e-1));mon2=list(combinations_with_replacement(range(u),e));mp={x:i for i,x in enumerate(mon2)};
        R=np.zeros((len(mon1)*len(B),len(mon2)*v),dtype=np.int64)
        for l,h in enumerate(mon1):
            for k in range(u):
                j=mp[tuple(sorted(h+(k,)))];R[l*len(B):(l+1)*len(B),j*v:(j+1)*v]=B[:,k,:]
        f=len(mon2)*v-C.rank_mod(R,p);out.append((m,e,f))
        if f<M.r:return out
 return out

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--one',action='store_true');pa.add_argument('--D',type=int,default=5);a=pa.parse_args()
 r=11 if a.one else 10;M=Model(C.Field(0),4,r) if a.one else ModelTwo(C.Field(0),4,r);Ls=[M.envelopes(*q)[0] for q in C.PAIRS];tag='TRACE' if a.one else 'BOTH';
 pp=Path('C-FMM-1204-WIDTH4-PAIR-CAPS-R11-CHAR0.json' if a.one else 'C-FMM-1209-WIDTH4-TWO-RANKTWO-MASK-PAIR-CAPS.json');data=json.loads(pp.read_text())['surviving'];
 allR=[];fail=[]
 for m,s in enumerate(C.PAIRS):
    S=sorted({z['ijk'[m]] for z in data});FF=set();Ts=[]
    for j in S:
        Z=series(M,s,Ls[m][j]['basis'],a.D,1009);Ts.append(dict(index=j,tests=Z));
        if any(z[2]<r for z in Z):FF.add(j)
    allR.append(Ts);fail.append(FF);print(m,'checked',len(S),'failed',len(FF),flush=True)
 out=[z for z in data if all(z['ijk'[m]] not in fail[m] for m in range(3))];print('survivors',len(out),'of',len(data))
 Path(f'C-FMM-1212-WIDTH4-{tag}-R{r}-PAIR-APOLAR-HILBERT.json').write_text(json.dumps(dict(width=4,caps=len(data),tests=allR,surviving=out),indent=2)+'\n')
