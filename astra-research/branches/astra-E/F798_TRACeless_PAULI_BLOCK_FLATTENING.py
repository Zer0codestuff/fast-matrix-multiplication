#!/usr/bin/env python3
"""S=0 bounded-rank complexes, rank-full determinant coordinate in the short block."""
import F731_full22_linear_rank_scout as f
import numpy as np
from itertools import combinations
from collections import Counter
import json,sys

def evaluate(L):
 r,m=L[0].shape
 if not r:return None
 C=np.zeros((6*m,3*r),dtype=np.int64)
 for j in range(3):C[j*m:(j+1)*m,j*r:(j+1)*r]=L[j].T
 for k,(i,j) in enumerate(combinations(range(3),2),3):
  C[k*m:(k+1)*m,i*r:(i+1)*r]=L[j].T
  C[k*m:(k+1)*m,j*r:(j+1)*r]=L[i].T
 R=np.split(f.ns(C),3,axis=1)
 if not R[0].size:return None
 H=np.block([[R[1]@L[2],2*(R[0]@L[1])],[2*(R[2]@L[0]),-R[1]@L[2]]])%f.P
 return f.rank(H),r,R,G if False else H

if __name__=='__main__':
 n=int(sys.argv[1]);rng=np.random.default_rng(798)
 hist=Counter();best=None;tests=0
 for i in range(n):
  m=int(rng.integers(1,11));q=int(rng.integers(0,3*m))
  typ=['simple','two','three','four','full'][i%5]
  U=f.gen(rng,m,q,typ);L=np.split(f.ns(U),3,axis=1)
  o=evaluate(L)
  if o is None:continue
  h,r,R,H=o;tests+=1;hist[h-r]+=1
  if best is None or h*best['r']>r*best['h']:
   best=dict(h=h,r=r,i=i,m=m,style=typ,U=U.tolist(),L=[x.tolist()for x in L],R=[x.tolist()for x in R]);print('best',h,r,i,flush=True)
  if h>r:break
 print(dict(tested=tests,hist=dict(hist),best=best),flush=True)
