#!/usr/bin/env python3
"""Merge compatible exact cuts, checking mask identity on all certificate joins."""
from pair49_shrink import *
F=json.loads((H/'pair49_n14_low_two_step_prefix.json').read_text())['types']
A={d['type']:d for d in F};count=Counter()
degs=[H/'pair49_n14_deep_eligible_peeling_prefix_multiplicity.jsonl']
planes=sorted(p for p in H.glob('pair49_n14_same_mode_plane*.jsonl') if 'lowwide' not in p.stem)
for ff in degs+planes:
  if not ff.exists():continue
  for l in ff.read_text().splitlines():
    try:u=json.loads(l)
    except json.JSONDecodeError:continue
    D=A[u['type']];assert D['masks']==u['masks']
    b=D['certificate']
    def union(k,Q):
        W=b.setdefault(k,{})
        for m,V in Q.items():W[m]=sorted(set(W.get(m,[]))|set(V))
    if ff in degs:
        if u['closed']:D['proved_no_binary']=True
        if not u.get('rankdata'):continue
        d={m:set(X)-set(u['remaining'][m]) for m,X in u['initial'].items()}
        union('banned_directions',d)
        Y=b.setdefault('pair_cuts',[])
        Y.extend(x for x in u['rankdata'] if x not in Y)
        count['two_modes']+=len(u['rankdata'])
    else:
        if u['closed']:
            p=H/u['DRAT_verified'];assert p.exists() and 's VERIFIED' in p.read_text()
            D['proved_no_binary']=True
        union('banned_directions',u['banned'])
        union('forced_cap1',u['cap1'])
        for m,Q in u['plane_pairs'].items():
            K=b.setdefault('same_mode_forbidden_pairs',{}).setdefault(m,[])
            have={tuple(x) for x in K};K.extend(x for x in Q if tuple(x) not in have)
            count['same_mode']+=len(Q)
p=H/'pair49_n14_enriched_prefix.json';p.write_text(json.dumps({'types':F},separators=(',',':'))+chr(10))
print(dict(count),flush=True)
