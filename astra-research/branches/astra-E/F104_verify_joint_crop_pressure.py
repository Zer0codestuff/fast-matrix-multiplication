"""Outward interval exact pressure comparison on the jointly cropped orbit census."""
from pathlib import Path
from flint import arb,fmpq,ctx
from collections import Counter
import json,sys
p=Path(__file__).parent
ctx.prec=220
n=30;q=int(sys.argv[1]);lo=fmpq(27550343536,10**10)/3;hi=fmpq(27550343538,10**10)/3;x=arb(2)**arb(lo)
J={};R=[];Z=Counter()
for row in (p/f'F104-LITA-30-joint-crop-delete{q}-pressure.txt').read_text().splitlines():
  k,v,s,b,g,m1,m2,m3=map(int,row.split());Z[k]+=g
  if k==0:assert (v,s,b)==(27000,9366,1254);continue
  if v not in J:J[v]=arb(v)**arb(hi)
  y=s+b*x;t=y-J[v];assert t>0,(k,v,s,b,m1,m2,m3,t)
  R.append(((y/J[v]).lower().fmpq(),k,v,s,b,m1,m2,m3))
a,k,v,s,b,m1,m2,m3=min(R);assert len(Z)==q+1;
Q=dict(cap_deleted=q,order_orbits=dict(Z),total=sum(Z.values()),profiles=len(R),closest_crop=dict(total_drop=k,volume=v,unpaired=s,pair=b,deleted_masks=[m1,m2,m3]),all_joint_pressure_strict_min_lower=str(a),approx=float(str(a).split('/')[0])/float(str(a).split('/')[-1]),scope='joint literal coordinate crops with total deleted ≤ cap and optimal surviving named P4 matchings, fixed LITA chart only');print(Q,flush=True)
(p/f'F104-LITA-30-joint-crop-delete{q}-pressure-exact.json').write_text(json.dumps(Q,indent=2)+'\n')
