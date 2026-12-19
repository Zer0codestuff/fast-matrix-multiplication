#!/usr/bin/env python3
"""Union exact artifacts and report remaining n9 mask counts without double-counting."""
from pathlib import Path
from collections import Counter
import json
H=Path(__file__).resolve().parent
D=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
P0=H/'deep_removals_AT47_n9_postcodim1_masks_local_outer_mod4_0_201.json'
P1=H/(P0.stem+'_joint_out_0_201_isotopes.json')
allJ={j for d in D for j in d['masks']}
assert len(allJ)==9045 and sum(len(d['masks']) for d in D)==9045
C=Counter();left=set(allJ)
if P0.exists():left0=set(json.loads(P0.read_text())['not_blocked']);assert left0<=left;C['outer_two']=len(left-left0);left=left0
if P1.exists():left0=set(json.loads(P1.read_text())['not_blocked']);assert left0<=left;C['outer_one_and_joint_extra']=len(left-left0);left=left0
visited=[];pending=[];binary_positive=[]
cross=set()
for f in H.glob('deep_n9_cross_seed_fano*.jsonl'):
    if f.name.endswith('before_maxmode_fix.jsonl'):continue
    for line in f.read_text().splitlines():
        try:u=json.loads(line)
        except json.JSONDecodeError:continue
        if u.get('candidates')==[]:cross.add(tuple(map(tuple,u['relations'])))
for i,d in enumerate(D):
    W=set(d['masks'])&left
    logs=[H/f'deep_n9_fano_{method}_{i}.log' for method in ('smart','screened','fast')]
    very=[l.read_text().splitlines() for l in logs if l.exists()]
    very=[rows for rows in very if rows and rows[-1].startswith('summary ')]
    if not very:
        if W and max(d['rank_type'])==7 and tuple(map(tuple,d['relations'])) in cross:
            C['binary_gadget_cross_seed']+=len(W);left-=W;visited.append(i)
        elif W:pending.append((i,len(W)))
        continue
    f=very[0];assert all(x[-1].split()[-1]==f[-1].split()[-1] for x in very)
    if int(f[-1].split()[-1])==0:
        C['binary_gadget_extra']+=len(W);left-=W;visited.append(i)
    elif len(d['masks'])>0:binary_positive.append(i)
assert sum(C.values())+len(left)==len(allJ)
X={'counts':C,'fano_negative_types':visited,'positive_types':binary_positive,'pending_types':pending,'remaining':sorted(left)}
(H/'deep_n9_latest_checkpoint.json').write_text(json.dumps(X,separators=(',',':'))+'\n')
print(dict(C),'remaining',len(left),'types pending',len(pending),'positive pending',binary_positive,flush=True)
