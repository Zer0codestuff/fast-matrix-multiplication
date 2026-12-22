#!/usr/bin/env python3
"""Explore low-degree exact algebraic recognition of a high-precision mixed core."""
from pathlib import Path
import json
from mpmath import mp
from itertools import product

def main():
 import sys
 f=sys.argv[1]
 D=json.loads(Path(f).read_bytes());mp.dps=min(int(D['precision_bits']*.275),int(-mp.log10(D['max_absolute_all_Brent_and_rank_error']))-7)
 O=[mp.mpf(v) for v in D['raw_factors']]
 def probe(i):
  u=O[i];v=mp.nint(u);x=(u-v)*D['relative_scale']
  if x==0:return None
  for d in range(1,11):
   for c in (10**12,10**24,10**40):
    if (d+1)*mp.log10(c)>mp.dps-10:continue
    q=mp.pslq(mp.matrix([x**j for j in range(d+1)]),tol=mp.mpf(10)**(-mp.dps+10),maxcoeff=c,maxsteps=2000)
    if q is not None:
     print('candidate',i,'center',v,'scale',D['relative_scale'],'coeffs',q,flush=True)
     return dict(coord=i,center=int(v),scale=D['relative_scale'],coeffs=q)
  return None
 J=[2,3,8,11,17,20,34,36,47,51,60,95,96,98,191,341,412,500,745]
 V=[]
 for i in J:
  q=probe(i)
  if q is not None:V.append(q)
 out=dict(source=f,precision=mp.dps,small_degree_candidates=V)
 f=Path('scout-D1007-DPS48-mixed-completion-pslq.json')
 f.write_text(json.dumps(out,indent=2)+'\n')
 print('done',len(V),flush=True)
if __name__=='__main__':main()
