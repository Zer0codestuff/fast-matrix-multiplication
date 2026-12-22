#!/usr/bin/env python3
"""Actual parabolic Borel on the one-cut width4 trace mask."""
from collections import defaultdict
from itertools import product
from pathlib import Path
import argparse,json
from scout_C1202_trace_mask_generic_width_borel import Model, C
from scout_C1203_trace_mask_sparse_weight_engine import test

class FullSingle(Model):
 def __init__(self,F,t=4,r=11):
    super().__init__(F,t,r);self.myshear=[(h,l) for h,l in product(range(2),range(2,t))]
    self.rr+= [(h+2,l+2) for h,l in self.myshear]
    native=list(self.native[0].reshape(-1));idx={p:k for k,p in enumerate(self.triples)}
    for g in range(len(self.rr)):
      T=defaultdict(int)
      for *q,c in self.T:
        for i in range(3):
          for j,d in self.act(i,g,q[i]).items():
            u=q.copy();u[i]=j;T[tuple(u)]+=c*d
      assert not any(F.r(v) for v in T.values())
 def act(self,m,g,i):
    if g<self.t-1:return super().act(m,g,i)
    h,l=self.myshear[g-(self.t-1)]
    if m==0:return {}
    u,j=(self.B if m==1 else self.C)[i]
    if m==1 and j==l:return {self.B.index((0,0) if (u,h)==(1,1) else (u,h)):-1 if (u,h)==(1,1) else 1}
    if m==2 and j==h:return {self.C.index((u,l)):-1}
    return {}

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--p',type=int,default=0);A.add_argument('--width',type=int,default=4);A.add_argument('--r',type=int,default=11);a=A.parse_args()
    M=FullSingle(C.Field(a.p),a.width,a.r);R=test(M,a.r)
    Path(f'C-FMM-1235-WIDTH{a.width}-SINGLE-TRACE-FULL-BOREL-R{a.r}-CHAR{a.p}.json').write_text(json.dumps(R,indent=2)+'\n')
