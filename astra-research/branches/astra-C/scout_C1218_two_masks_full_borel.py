#!/usr/bin/env python3
"""Use the full non-reductive Borel, including vanishing-overlap off-diagonal width shifts."""
import argparse,json
from pathlib import Path
from itertools import product
from scout_C1208_two_ranktwo_masks_borel_model import ModelTwo, C
from scout_C1217_two_masks_hidden_shear import act,above
from scout_C1203_trace_mask_sparse_weight_engine import test

class Full(ModelTwo):
 def __init__(self,F,r=10):
    super().__init__(F,4,r)
    pi=[2,3,0,1]; self.W=[[tuple(w[j] for j in pi) for w in Q] for Q in self.W]
    self.rr=[(2,3),(0,1)]+list(product(range(2),range(2,4))); self.wi=list(range(4))
    t=list(self.native[0].reshape(-1))
    for h,l in self.rr[2:]: assert not any(F.r(a) for a in above(self,h,l,t))
 def act(self,m,g,i):
    if g<2:return super().act(m,g,i)
    h,l=self.rr[g];return act(self,h,l,m,i)

if __name__=='__main__':
    A=argparse.ArgumentParser();A.add_argument('--p',type=int,default=0);a=A.parse_args()
    M=Full(C.Field(a.p));R=test(M,10)
    Path(f'C-FMM-1218-WIDTH4-BOTH-FULL-BOREL-R10-CHAR{a.p}.json').write_text(json.dumps(R,indent=2)+'\n')
