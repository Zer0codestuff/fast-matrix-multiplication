#!/usr/bin/env python3
"""Union arithmetic and exact binary radius-ten C5 obstructions."""
from pair49_shrink import *

def lines(p):
    if p.exists():
        for l in p.read_text().splitlines():
            try:yield json.loads(l)
            except json.JSONDecodeError:continue

if __name__=='__main__':
    F=json.loads((H/'deep_removals_types_C5_n10_orbits.json').read_text())
    allJ={u for d in F for u in d['masks']}
    assert len(allJ)==sum(len(d['masks']) for d in F)==136206
    D=json.loads((H/'deep_removals_C5_n10_postcodim1_masks_local_outer_mod4_0_201_isotopes.json').read_text())
    U=set(D['not_blocked'])
    J={a['type']:a for a in lines(H/'deep_n10_fast_min_C5.journal.jsonl')}
    K={i for i,d in J.items() if d['decompositions']==[[list(z) for z in sorted(map(tuple,F[i]['terms']))]]}
    for d in json.loads((H/'deep_n10_C5_low_min.json').read_text()):
        if d['unique_min10']:K.add(d['type'])
    base={m for i in K for m in F[i]['masks']}
    B=base-U;C=Counter({'double_exterior':len(B)})
    def put(z,M):
        h=set(M);assert h<=allJ
        C[z]+=len(h-B);B.update(h)
    for d in lines(H/'deep_n10_C5_fano.jsonl'):
        j=d['type']
        if d['status']!='complete':continue
        assert j in K
        if not d['local']:
            put('no_disjoint_binary',F[j]['masks']);continue
        M=defaultdict(list)
        for a in d['ambient']:
            M[tuple(a['orbit'])].append(a['compatible_mod4'])
        for q,o in M.items():
            assert len(o)==len(d['local'])
            if not any(o):put('ambient_mod4',q)
    for f in H.glob('rank47_local_exact_C5_n10_*.json'):
        q=json.loads(f.read_text());i=q['type']
        if q['result'] is False and i in K:put('disjoint_exact_cp',F[i]['masks'])
    for p in H.glob('joint_three_C5_11_*.jsonl'):
      for d in lines(p):
        if d['solution'] is not False:continue
        f=H/f"local_outer_joint_three_proof_C5_n10_{d['mask']}_drat.log"
        if f.exists() and 's VERIFIED' in f.read_text():
            put('three_mode_joint_DRAT',d['orbit'])
    C['remaining']=len(allJ-B);assert sum(C.values())==len(allJ)
    X={'counts':C,'minima_unique_types':len(K),'minima_unique_masks':len(base),'remaining':sorted(allJ-B)}
    print('types with unique minima',len(K),'masks',len(base),dict(C),flush=True)
    (H/'deep_n10_C5_checkpoint.json').write_text(json.dumps(X,separators=(',',':'))+chr(10))
