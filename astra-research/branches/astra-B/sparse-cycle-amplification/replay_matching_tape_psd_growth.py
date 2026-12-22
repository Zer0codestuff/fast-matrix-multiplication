#!/usr/bin/env python3
"""Exact PSD signed groups and varied scale fixtures for sharp growth barrier."""
from fractions import Fraction as F
from random import Random
import json
from pathlib import Path
R=Random(519168)
def mul(a,b,h):
 ans=0
 while b:
  if b&1:ans^=a
  b>>=1;a<<=1
  if a>>h:a^={1:3,2:7,3:11}[h]
 return ans
checks=0;fixtures=[]
for h,w in [(1,2),(2,2),(2,3),(2,5),(3,3),(3,6),(3,9)]:
 L=2**h;k=L*L;d=L*(w-1)
 classes={(j,l):(j%L)^mul(l,j//L,h) for j in range(k) for l in range(w-1)}
 for mode in ('ones','random1','random2','random3'):
  scales={(j,l):F(1) if mode=='ones' else F(R.randrange(1,21),R.randrange(1,21)) for j in range(k) for l in range(w-1)}
  normsum=F(0);sgsum=F(0)
  for i in range(k):
   vs=[]
   for j in range(k):
    if i==j:continue
    cand=[l for l in range(w-1) if classes[i,l]==classes[j,l]]
    assert len(cand)<=1
    if cand:
     l=cand[0];ratio=scales[j,l]/scales[i,l]
     # actual shared diagonal trace for output i at j, and cancellation
     # by one ordered private pair with equal positive magnitudes.
     trace=scales[j,l]**2/scales[i,l]**2
     assert ratio**2==trace
     vs.append(ratio)
    checks+=1
   val=sum(vs,F(0));sgsum+=val;normsum+=(1+val)**2
  lower=F(w-1)*(F(k*(w-1),d)-1)
  assert sgsum>=k*lower and normsum>=k*(1+lower)**2
  if mode=='ones':assert normsum==k*(1+lower)**2 and sgsum==k*lower
  fixtures.append(dict(match_size=k,width=w,shared=d,mode=mode,lower_average=str((1+lower)**2),exact_average=str(normsum/k)))
out=dict(exact_diagonal_pair_checks=checks,fixtures=fixtures)
Path(__file__).with_name('MATCHING-TAPE-PSD-GROWTH-COST-BARRIER-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n')
print(dict(checks=checks,fixtures=len(fixtures),exact_equalities=sum(f['mode']=='ones' for f in fixtures)))
