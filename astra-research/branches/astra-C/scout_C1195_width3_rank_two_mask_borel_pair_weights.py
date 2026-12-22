#!/usr/bin/env python3
"""Exact pair quotient weight inventory for one-sided trace-cut M22,3 (4×5×6)."""
from itertools import product
import json
from pathlib import Path
from verify_C1160_octonion_local_compression import rat_rref

def init():
 A=list(product(range(2),repeat=2)); B=[(0,0),(0,1),(1,0),(0,2),(1,2)];C=list(product(range(2),range(3)))
 e=[[int(i==j) for i in range(5)] for j in range(5)]
 def sub(x,y):return tuple(a-b for a,b in zip(x,y))
 WA=[sub(e[k+2],e[i]) for i,k in A]
 WB=[sub(e[4 if j==2 else j+2],e[k+2]) for k,j in B]
 WC=[sub(e[i],e[4 if j==2 else j+2]) for i,j in C]
 W=[WA,WB,WC];T=[(A.index((i,k)),B.index((k,j) if (k,j)!=(1,1) else (0,0)),C.index((i,j)),1 if (k,j)!=(1,1) else -1) for i,k,j in product(range(2),range(2),range(3))]
 return W,T
if __name__=='__main__':
 W,T=init();out=[]
 for m,n,s in ((0,1,2),(0,2,1),(1,2,0)):
    wgt={}
    for i,j in product(range(len(W[m])),range(len(W[n]))):
        w=tuple(a+b for a,b in zip(W[m][i],W[n][j]));wgt.setdefault(w,[]).append((i,j))
    z=[]
    for w,slots in sorted(wgt.items()):
        A=[[sum(q[-1] for q in T if q[m]==i and q[n]==j and q[s]==v) for i,j in slots] for v in range(len(W[s]))];rr=len(rat_rref(A)[1]);
        z.append(dict(weight=w,slots=slots,old_rank=rr,extra_weight_dim=len(slots)-rr));
    out.append(dict(pair=[m,n],extra_total=8-len(W[s]),weights=z));print((m,n),'extra budget',8-len(W[s]),'weight dim',[(k['extra_weight_dim'],k['old_rank'],k['weight']) for k in z]);
 Path('C-FMM-1195-WIDTH3-TRACE-MASK-TORUS-WEIGHTS.json').write_text(json.dumps(out,indent=2)+'\n')
