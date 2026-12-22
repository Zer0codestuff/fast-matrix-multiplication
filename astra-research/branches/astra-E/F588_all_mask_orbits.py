#!/usr/bin/env python3
from pathlib import Path
from itertools import permutations, product
import json
from F588_target_all_gauges import evaluate

E=((0,1),(1,2),(2,0));bits=list(product((0,1),repeat=3))
SY={x:[2*x[i]+x[j] for i,j in E] for x in bits}
def nonred(D):
 return [None if not d else any(all(bool(D[j]>>SY[x][j]&1 and D[j]>>SY[y][j]&1)==(i==j) for j in range(3)) for x,y in product(bits,repeat=2)) for i,d in enumerate(D)]
trans=[]
for p,fs in product(permutations(range(3)),bits):
 tables=[]
 for i,(a,b) in enumerate(E):
  a,b=p[a],p[b]
  rev=(a,b) not in E
  j=E.index((b,a) if rev else (a,b))
  t=[]
  for mask in range(15):
   y=0
   for k in range(4):
    if mask>>k&1:
     u,v=divmod(k,2)
     u,v=u^fs[a],v^fs[b]
     y|=1<<(2*v+u if rev else 2*u+v)
   t.append(y)
  tables.append((j,t))
 trans.append(tables)
def orbit(D):
 o=set()
 for tr in trans:
  n=[0]*3
  for i,(j,t) in enumerate(tr):n[j]=t[D[i]]
  o.add(tuple(n))
 return o
def pure_axis(D):
 return [d in (3,5,10,12) for d in D]
seen=set();ans=[]
for D in product(range(15),repeat=3):
 if D in seen:continue
 o=orbit(D);seen.update(o)
 assert D==min(o)
 x=evaluate(D)
 if x is None:continue
 x['orbit_size']=len(o);x['nonredundant']=nonred(D);x['pure_axis_mask']=pure_axis(D)
 ans.append(x)
ans.sort(key=lambda x:-x['gain_log2'])
p=Path(__file__).parent
(p/'F588_ALL_MASK_ORBITS_MATCHED.json').write_text(json.dumps(ans,indent=1)+'\n')
def fmt(a):return [{k:v for k,v in x.items() if k not in ('all_fixed_matrices_pf','candidate_matrix','fixed_best_matrix','candidate_policy')} for x in a]
print(json.dumps({'orbits_nonzero':len(ans),'gain_over_0_001':sum(x['gain_log2']>.001 for x in ans),'top':fmt(ans[:8]),'top_nonredundant_no_pure_axis':fmt([x for x in ans if False not in x['nonredundant'] and not any(x['pure_axis_mask'])][:12])},indent=1))
