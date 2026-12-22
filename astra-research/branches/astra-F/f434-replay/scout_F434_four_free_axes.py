from pathlib import Path
import json
p=Path(__file__).parent
root=p.parent/'f428-replay'
qf=root/'scout_F428_rank17_padic_reconstruct.py'
H=globals().copy();H['__file__']=str(qf)
exec(compile(qf.read_text().split('rng=random.Random(428)')[0],str(qf),'exec'),H)
from itertools import product
E=json.loads((p.parent/'f432-replay/verify_F432_uniform_split17.json').read_text())['eight_ordinary_Z_rank_17']
U=H['U'];q=H['J']['binary_slot_factors'];solver=H['solve_system']
Y=[]
for i in [0,2]:
 e=E[i];R=e['nonzero_residual']
 C=[R.get(str(256*u+16*v+w),0)for u,v,w in product(*U)]
 G=solver(q,C,stop=48)
 assert G['status']=='exact rational'
 U0=G['forced']
 for v in U0:
  rows=[];archive=[]
  for t in (0,-1,1,-2,2,-3,3,-4,4):
   J=U0.copy();J[v]+=2*t
   d=solver(q,C,J,stop=60)
   rows.append(d.get('slots'))
   archive.append(dict(level=d['level'],status=d['status']))
  print(e['slopes'],v,[d['status'] for d in archive],flush=True)
  Y.append(dict(slopes=e['slopes'],free_mask_index=v,constant=U0[v],samples=[0,-1,1,-2,2,-3,3,-4,4],slots=rows,target=C,status=archive))
(p/'scout_F434_four_free_axes.json').write_text(json.dumps(Y,indent=2,default=str)+'\n')
