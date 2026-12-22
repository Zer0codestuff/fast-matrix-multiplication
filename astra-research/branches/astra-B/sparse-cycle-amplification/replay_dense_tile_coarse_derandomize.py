#!/usr/bin/env python3
"""Finite exact conditional potentials; B3,D2, one forced fundamental cycle."""
from fractions import Fraction as F
from math import comb
from itertools import product
import json
from pathlib import Path
B,D,W=3,2,1;n=B*D;z=1+D//W
keys=tuple(product(range(B),repeat=2));cycle=((0,0),(1,0),(1,1),(0,1));cyc_perms={c:(0,1) if i<3 else (1,0) for i,c in enumerate(cycle)}
free=tuple(k for k in keys if k not in cyc_perms)
mask=lambda k,v:((k>>v)&1)
rect=[]
for A,B0 in product(range(1,1<<n),repeat=2):
 sa=A.bit_count();sb=B0.bit_count()
 rect.append((A,B0,3**((sa*sb+W-1)//W)*(2*n)**(8*(sa+sb))))

def moment(r,a,b):
 if not r:return F(1)
 return sum(F(comb(b,x)*comb(r-b,a-x)*z**x,comb(r,a)) for x in range(max(0,a+b-r),min(a,b)+1))
def assess(P, sel_debug=False):
 t=F(0);local=[]
 for A,B0,den in rect:
  v=F(1)
  for a,b in free:
   p=P[a,b];u=set(range(D))-set(p);w=set(range(D))-set(p.values());r=len(u)
   ca=sum(mask(A,a*D+i) for i in u);cb=sum(mask(B0,b*D+j) for j in w)
   hits=sum(mask(A,a*D+i)*mask(B0,b*D+j) for i,j in p.items())
   v*=z**hits*moment(r,ca,cb)
  t+=v/den
  if sel_debug:local.append(v)
 return (t,local) if sel_debug else t
P={k:{} for k in free};val,initloc=assess(P,True)
assert val<1
# Independent completions, no rectangle potential formula used in this count.
for rid in range(0,len(rect),113):
 A,B0,_=rect[rid]
 brute=F(sum(z**sum(mask(A,a*D+i)*mask(B0,b*D+(i^v)) for ((a,b),v) in zip(free,vs) for i in range(D)) for vs in product(range(2),repeat=len(free))),2**len(free))
 assert brute==initloc[rid]
checks=0
for k,i in product(free,range(D)):
 cand=[]
 for j in range(D):
  if j not in P[k].values():
   P[k][i]=j;cand.append((assess(P),j));del P[k][i]
 assert sum(v for v,j in cand)/len(cand)==val
 val,j=min(cand);P[k][i]=j
 checks+=1
assert val<1
for A,B0,den in rect:
 score=sum(mask(A,a*D+i)*mask(B0,b*D+j) for (a,b),p in P.items() for i,j in p.items())
 assert z**score<den
out=dict(rectangles=len(rect),exact_conditional_averages=checks,brute_mgf_checks=len(range(0,len(rect),113)),unforced_keys=len(free),score_lt_one=val<1)
Path(__file__).with_name('DENSE-TILE-COARSE-DETERMINISTIC-SHARP-ULTRASPARSE-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
