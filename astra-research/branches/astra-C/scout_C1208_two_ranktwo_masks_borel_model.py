#!/usr/bin/env python3
"""Disjoint opposed trace cuts: shared short input, physical long masks in widths {1,2} and {3,4}."""
from collections import defaultdict, Counter
from itertools import product
import argparse,json
from pathlib import Path
import numpy as np
import verify_C1200_trace_mask_border9_standalone as C
from scout_C1202_trace_mask_generic_width_borel import Model
from scout_C1203_trace_mask_sparse_weight_engine import test

class ModelTwo(Model):
 def __init__(self,F,t,r):
    assert t>=4
    self.F=F;self.negative=False;self.t=t;self.r=r
    A=list(product(range(2),repeat=2));delete=(1,1);deletc=(1,3)
    B=[(k,j) for k,j in product(range(2),range(t)) if (k,j)!=delete];D=[(k,j) for k,j in product(range(2),range(t)) if (k,j)!=deletc]
    self.A=A;self.B=B;self.C=D;self.dims=[4,2*t-1,2*t-1];self.triples=list(product(*[range(x) for x in self.dims]));self.rr=[(0,1),(2,3)]+[(j,j+1) for j in range(4,t-1)]
    self.N=t; e=[[int(i==j) for i in range(self.N)] for j in range(self.N)]
    self.wi=[2,3,0,1]+list(range(4,t));
    sub=lambda x,y:tuple(a-b for a,b in zip(x,y))
    self.W=[[sub(e[k+2],e[i]) for i,k in A],[sub(e[self.wi[j]],e[k+2]) for k,j in B],[sub(e[i],e[self.wi[j]]) for i,j in D]]
    self.T=[(A.index((i,k)),B.index((k,j) if (k,j)!=delete else (0,0)),D.index((i,j) if (i,j)!=deletc else (0,2)),(1 if (k,j)!=delete else -1)*(1 if (i,j)!=deletc else -1)) for i,k,j in product(range(2),range(2),range(t))]
    for g in range(len(self.rr)):
        z=defaultdict(int)
        for *q,c in self.T:
            assert all(not sum(self.W[m][q[m]][i] for m in range(3)) for i in range(self.N))
            for m in range(3):
                for j,u in self.act(m,g,q[m]).items():p=q.copy();p[m]=j;z[tuple(p)]+=c*u
        assert not any(F.r(v) for v in z.values()),(g,z)
    X=np.zeros(self.dims,dtype=object)
    for i,j,k,w in self.T:X[i,j,k]+=w
    self.native=[X]
 def act(self,m,g,i):
    if m==0:
        a,b=self.A[i]
        if g==0:return {self.A.index((1,b)):-1} if a==0 else {}
        if g==1:return {self.A.index((a,0)):1} if b==1 else {}
        return {}
    R=defaultdict(int)
    if m==1:
        a,b=self.B[i]
        def add(u,v):
            if u==(1,1):R[self.B.index((0,0))]-=v
            else:R[self.B.index(u)]+=v
        if g==1 and a==0:add((1,b),-1)
        al,bl=self.rr[g];
        if self.wi[b]==bl:add((a,self.wi.index(al)),1)
    else:
        a,b=self.C[i]
        def add(u,v):
            if u==(1,3):R[self.C.index((0,2))]-=v
            else:R[self.C.index(u)]+=v
        if g==0 and a==1:add((0,b),1)
        al,bl=self.rr[g];
        if self.wi[b]==al:add((a,self.wi.index(bl)),-1)
    return {i:x for i,x in R.items() if x}

if __name__=='__main__':
 pa=argparse.ArgumentParser();pa.add_argument('--p',type=int,default=0);pa.add_argument('--width',type=int,default=4);pa.add_argument('--r',type=int,default=10);a=pa.parse_args()
 F=C.Field(a.p);M=ModelTwo(F,a.width,a.r);Z=test(M,a.r)
 Path(f'C-FMM-1208-WIDTH{a.width}-TWO-RANKTWO-MASK-BORERLR{a.r}-CHAR{a.p}.json').write_text(json.dumps(Z,indent=2)+'\n')
