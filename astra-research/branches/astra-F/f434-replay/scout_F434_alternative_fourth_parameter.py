"""Choose alternative coordinate sections transverse to the fourth mod-2 tangent."""
from pathlib import Path
from itertools import product
import json
p=Path(__file__).parent
qf=p.parent/'f428-replay'/'scout_F428_rank17_padic_reconstruct.py'
src=qf.read_text().split('rng=random.Random(428)')[0]
src=src.replace('def solve_system(terms,X,fixed_free=None,stop=48):','def solve_system(terms,X,fixed_free=None,stop=48,forced_free=None):')
src=src.replace(" for j,c in enumerate(J0):\n  if j in prim:continue"," for j in sorted(range(len(J0)),key=lambda i:(i in (forced_free or ()),i)):\n  c=J0[j]\n  if j in prim:continue")
src=src.replace('return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free)','return dict(status=\'continued to depth without exact rational reconstruction\',level=n,rank=len(C),free=F0,forced=fixed_free,raw_lift=Y,modulus=M)')
H=globals().copy();H['__file__']=str(qf);exec(compile(src,str(qf),'exec'),H)
E=json.loads((p.parent/'f432-replay/verify_F432_uniform_split17.json').read_text())['eight_ordinary_Z_rank_17']
J=H['J'];U=H['U'];q=J['binary_slot_factors'];solver=H['solve_system']
e=E[0];R=e['nonzero_residual']
X=[R.get(str(256*u+16*v+w),0)for u,v,w in product(*U)]
c=solver(q,X,stop=2)
Y=c['raw_lift'];B=c['free'];F=list(B)
C={}
for a in F:
 J=B.copy();J[a]+=2
 C[a]=solver(q,X,J,stop=2)['raw_lift']
diff=[[t for t,x in enumerate(Y)if (x-C[a][t])%4]for a in F]
Z=[x for x in diff[-1]if x not in F and all(x not in G for G in diff[:-1])]
print('fourth-only mod4 coordinates',Z,flush=True)
rows=[]
for j in Z:
 r=[303,307,311,j]
 d=solver(q,X,stop=3,forced_free=set(r))
 if set(d['free'])!=set(r):continue
 t=d['free'].copy();t[j]+=2
 R=solver(q,X,t,stop=56,forced_free=set(r))
 print(j,d['free'][j],R['status'],R['level'],flush=True)
 if R['status']=='exact rational':
  Z0=[]
  for u in (-4,-3,-2,-1,0,1,2,3,4):
   t[j]=d['free'][j]+2*u
   F1=solver(q,X,t,stop=56,forced_free=set(r))
   Z0.append(F1.get('slots'))
  rows.append(dict(slopes=e['slopes'],free_mask_index=j,constant=d['free'][j],samples=list(range(-4,5)),slots=Z0,target=X))
(p/'scout_F434_alt_fourth_axes.json').write_text(json.dumps(rows,default=str)+'\n')
