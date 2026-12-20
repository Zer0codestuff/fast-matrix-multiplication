#!/usr/bin/env python3
"""Exploratory exact term valuation scan (raw gauge, not a lower bound)."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
P=Path(__file__).resolve().parent
S={'__file__':str(P/'strassen_nested_five_parameter_integral_linear_cycles.py')}
exec(compile(Path(S['__file__']).read_text().split('Rows=[];Labels=[];C=[]')[0],S['__file__'],'exec'),S)
M=S['M'];fmpq=S['fmpq'];v2=S['v2'];den=S['den']
seen={};Ps=[]
def polyid(p):
 z=tuple(sorted(p.to_dict().items()))
 if z not in seen:seen[z]=len(Ps);Ps.append(p)
 return seen[z]
I=[[[polyid(u) for u in V] for V in A] for A in M]
vals=[fmpq(t) for t in ('0','1/4','-1/4','1/2','-1/2','3/8','-3/8','5/8','-5/8')]
V=[fmpq(t) for t in ('1','-1','2','1/2','3')]
cnt=0;hist=Counter();best=None;examples=[]
for v in V:
 for stuw in product(vals,repeat=4):
  x=(*stuw,v);d=den(*x)
  if not d:continue
  z=[v2(p(*x)) for p in Ps];delta=-v2(d)
  w=[delta+sum(min(z[j] for j in I[m][i]) for m in range(3)) for i in range(48)]
  if max(w)>10000:raise RuntimeError('zero summand in sampled chart point')
  deficit=sum(max(0,-t) for t in w);bad=sum(t<0 for t in w);mn=min(w)
  hist[bad,deficit,mn]+=1;cnt+=1
  if best is None or (deficit,bad,-mn)<best:
   best=(deficit,bad,-mn);examples=[]
   print(cnt,'new best',best,'point',list(map(str,x)),'v',dict(Counter(w)),flush=True)
  if (deficit,bad,-mn)==best and len(examples)<32:
   examples.append((list(map(str,x)),w))
 print('finished v',v,'points',cnt,'best',best,flush=True)
Path(P/'strassen_nested_five_parameter_deficit_scan_m0.json').write_text(json.dumps({'points':cnt,'polys':len(Ps),'best':best,'examples':examples,'histogram':[(d,e,f,n) for (d,e,f),n in sorted(hist.items())]},indent=1)+'\n')
