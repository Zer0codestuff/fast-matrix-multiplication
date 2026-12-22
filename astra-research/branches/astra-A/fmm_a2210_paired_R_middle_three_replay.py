#!/usr/bin/env python3
from pathlib import Path
import json
from itertools import combinations
from fmm_a2203_kernel_dissection_no_double_replay import f
from fmm_a2209_six_crossed_paired_pencil_replay import rank,span,combos
J=next(x for x in json.load(open('FMM-A2150-actual-rational-compact-cores-result.json'))if x['k']==17)
A=[tuple(tuple(map(int,v))for v in t)for t in J['terms']]
R=f([(u,b,tuple(c[j]for j in (0,1,2,3,11)))for u,b,c in A]);iB=(0,1,2,3,8,9)
Z=combos([tuple(R.get((u,b,k),0)for k in range(5)for b in iB)for u in (0,1,2,10)])
M=[tuple(sum(v[i*6+j]<<j for j in range(6))for i in range(5))for v in Z]
spaces={span(L)for L in combinations(range(1,64),3)if rank(L)==3}
assert len(spaces)==1395
tight=[]
for P in spaces:
 K={tuple(min(x^y for y in P)for x in r)for r in M}
 if len(K)>4:continue
 assert len(K)==4
 D=[sum(x<<(6*i)for i,x in enumerate(r))for r in K if rank(r)==1]
 assert rank(D)<2
 tight.append(sorted(P))
assert len(tight)==3
O=dict(cases=len(spaces),dim_2_image_cases=sorted(tight))
print(O,flush=True)
Path('FMM-A2210-paired-R-three-space-audit.json').write_text(json.dumps(O,indent=2)+'\n')
