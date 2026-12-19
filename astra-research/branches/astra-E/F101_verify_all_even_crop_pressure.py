"""Outward interval exact certificates for all one-axis coordinate crops of n30 under its named P4 palette."""
from pathlib import Path
from flint import arb,fmpq,ctx
import json,sys
p=Path(__file__).parent
ctx.prec=220
n=30;lo=fmpq(27550343536,10**10)/3;hi=fmpq(27550343538,10**10)/3;x=arb(2)**arb(lo)
J={m:arb(n*n*m)**arb(hi) for m in range(1,n)}
for j in map(int,sys.argv[1:]):
 f=p/f'F101-LITA-30-axis{j}-all-crop-pressure.txt';data=[];A=[]
 for z in f.read_text().splitlines():
   m,s,q,k,b=map(int,z.split());v=s+q*x;h=v-J[m];assert h>0,(j,m,s,q,k,b,h);data.append((m,s,q,k,b,h));A.append(((v/J[m]).lower().fmpq(),m,s,q,k,b))
 a,m,s,q,k,b=min(A);assert sum(z[3]for z in data)==8958
 Q=dict(axis=j,distinct_cropped_profiles=len(data),all_orbit_reps=sum(z[3]for z in data),bound_on_every_crop_pressure=str(a),closest_crop=dict(mask=b,size=m,singletons=s,pairs=q),coarse_lower_display=float(str(a).split('/')[0])/float(str(a).split('/')[-1]));print(Q,flush=True)
 (p/f'F101-LITA-30-axis{j}-all-crop-pressure-exact.json').write_text(json.dumps(Q,indent=2)+'\n')
