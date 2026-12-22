#!/usr/bin/env python3
"""Check common directed unit edges of the three local physical charts."""
from pathlib import Path
from hashlib import sha256
import json
I=[Path('verify-D'+j+'.json')for j in ('1206-DPS48-D887-regular-exterior-lattice',
   '1204-DPS48-D887-finite-removable-guard','1202-DPS48-D887-infinity-unit-guards')]
D=[json.loads(p.read_bytes())for p in I]
O=[]
for a in range(3):
 G=[]
 for k,T in enumerate(D):
    if not any(j['a']==a for j in T):continue
    U=next(j for j in T if j['a']==a)
    G.append(set(map(tuple,U['edges'if k==0 else 'stable_edges'])))
 H=set.intersection(*G)
 assert len(H)==512 and all(X==H for X in G)
 by=[]
 for root in range(32):
    seen={root};trace=[]
    for _ in range(32):
       new=[(i,j)for i,j in sorted(H)if i in seen and j not in seen]
       if not new:break
       for i,j in new:
         if j not in seen:seen.add(j);trace.append([i,j])
    assert len(seen)==32 and len(trace)==31
    by.append(trace)
 O.append(dict(vertex=a,edges=sorted(H),outward_spanning_trees_by_root=by))
q=Path('verify-D1223-DPS48-common-unit-anchor-graph.json')
s=json.dumps(dict(inputs={str(p):sha256(p.read_bytes()).hexdigest()for p in I},vertices=O),separators=(',',':'))+'\n'
q.write_text(s);print(sha256(s.encode()).hexdigest())
