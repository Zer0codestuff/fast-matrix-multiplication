"""Generate residue numerators and pole exponent vectors for all local P1(F2)^3 strata."""
from pathlib import Path
from itertools import product
from hashlib import sha256
import json
p=Path(__file__).parent
P=p.parent.parent/'astra-D'/'verify-D1069-DPS48-independent-vertex-integral-laurent.json'
raw=P.read_bytes();assert sha256(raw).hexdigest()=='312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7'
D=json.loads(raw)['slot_factors']
J=[]
for state in product((0,1,2),repeat=3):
 R=[]
 for s in D:
  N=[];E=[0,0,0]
  for a in s:
   d=a[0][0];assert all(k==d for k,L in a)
   g=[max((q[j]for _,L in a for q,c in L),default=0)for j in range(3)]
   for j,z in enumerate(state):
    E[j]+=(d[2*j]if z==0 else d[2*j+1] if z==1 else g[j]-d[2*j]-d[2*j+1])
   z=[sum(c for q,c in L if all(state[j]==1 or (q[j]==(0 if state[j]==0 else g[j]))for j in range(3)))for _,L in a]
   N.append(z)
  R.append(dict(E=E,N=N))
 J.append(dict(state=state,terms=R))
with (p/'F458_residue_boundaries.in').open('w')as f:
 print(len(J),file=f)
 for t in J:
  print(*t['state'],file=f)
  for s in t['terms']:
   print(*s['E'],*(sum((v%2)<<j for j,v in enumerate(a))for a in s['N']),file=f)
(p/'scout_F458_D1069_all_residue_boundary_invariants.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
