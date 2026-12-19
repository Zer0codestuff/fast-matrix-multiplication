#!/usr/bin/env python3
"""Overlay independently reproved projected-rank cuts on the absolute n14 low-type IDs."""
from pair49_shrink import *
F=json.loads((H/'pair49_n14_low_two_step_wholelow.json').read_text())['types']
A={d['type']:d for d in F}
Q=json.loads((H/'pair49_dps_n14_projected_weight_code.json').read_text())['types']
seen=Counter()
for x in Q:
    d=A[x['type']];assert x['masks']==d['masks']
    b=d['certificate'];D={q['mode']:q for q in x['modes']}
    b['code_projected_cuts']=D
    O=[]
    for m,num,dist,W in b['substitution']:
        if m in D:
            u=D[m];assert u['rank_type']==d['rank_type'] and u['before']==num
            for v in u['projected_exclusions']:
                assert W[v][0]<13
                W[v]=(13,None,None,None,None)
                seen['replaced_bounded_directions']+=1
            X=[int(v) for v,p in W.items() if p[0]<13]
            assert X==u['after']
            num=len(X);dist=all(w[0]>=12 for w in W.values())
            if len(system_cols(X))<d['rank_type'][m] or (dist and num<13):
                d['proved_no_binary']=True
                seen['closed_modes']+=1
        O.append((m,num,dist,W))
    b['substitution']=O
P=H/'pair49_n14_low_two_step_code.json';R=P.with_suffix('.tmp')
R.write_text(json.dumps({'types':F},separators=(',',':'))+chr(10));R.replace(P)
print(dict(seen),flush=True)
