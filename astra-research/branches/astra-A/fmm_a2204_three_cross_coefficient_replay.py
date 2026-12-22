#!/usr/bin/env python3
"""Independent signed entry audit for A2204's three-way crossed obstruction."""
from pathlib import Path
import json
from itertools import product
from collections import Counter
import sympy as S
from fmm_a2203_kernel_dissection_no_double_replay import f

def main():
 J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
 A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
 def Aleft(a):return a[4],a[6]-a[7],a[8],a[11]
 def Cr(c):return c[0],c[1],c[2],c[3],c[4],c[6],c[7]+c[8],c[10],c[11]
 W=f([(u,b,Cr(c)) for u,b,c in A])
 slices={i:{(u,v):x for (u,b,v),x in W.items()if b==i}for i in [4,5,6,7]}
 assert slices=={4:{(5,5):1},5:{(6,6):1,(7,6):1},6:{},7:{(9,7):1}}
 V=f([(Aleft(u),b,c)for u,b,c in A])
 L=f([(Aleft(u),b[5:7],c)for u,b,c in A])
 mats=[S.zeros(4,2)for _ in range(3)]
 for (u,b,c),v in L.items():
    if c==8:
       assert L.get((u,b,7),0)==-v;continue
    mats[[5,7,9].index(c)][u,b]=v
 u0,u1,u2,u3=(S.eye(4)[:,i]for i in range(4))
 assert mats==[S.Matrix.hstack(u2,-u2),
               S.Matrix.hstack(u1-u3,S.zeros(4,1)),
               S.Matrix.hstack(-u2-u3,u0+u1+u2)]
 binary={i:0 for i in [0,1,2]}
 for a,b,c in product(range(2),repeat=3):
    K=a*mats[0]+b*mats[1]+c*mats[2];r=0 if not any(w%2 for w in K) else 1
    if r and any(int(K.extract([u,v],[0,1]).det())%2 for u in range(4)for v in range(u+1,4)):r=2
    assert not(c and r<=1);binary[r]+=1
 out=dict(full_quotient_slices={j:[[i,k,x]for (i,k),x in sorted(Z.items())]for j,Z in slices.items()},
          left_paired_after_middle_plane=[[list(map(int,r))for r in M.tolist()]for M in mats],binary_ranks=binary)
 Path('FMM-A2204-core17-three-cross-coefficient-audit.json').write_text(json.dumps(out,indent=2)+'\n')
 print(out,flush=True)
if __name__=='__main__':main()
