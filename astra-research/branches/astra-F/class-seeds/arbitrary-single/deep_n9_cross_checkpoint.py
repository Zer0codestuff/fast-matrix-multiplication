#!/usr/bin/env python3
"""Union arithmetic and exact binary radius-nine closures in each rank-47 seed."""
from pair49_shrink import *
def main():
    key=lambda d:tuple(tuple(v) for v in d['relations'])
    F=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
    transfer={j:key(d) for j,d in enumerate(F) if max(d['rank_type'])==7}
    closed=set()
    for f in H.glob('deep_n9_fano_fast_*.json'):
        try:A=json.loads(f.read_text())
        except json.JSONDecodeError:continue
        if not isinstance(A,list):continue
        for d in A:
            if d.get('type') in transfer and d.get('candidates')==[]:closed.add(transfer[d['type']])
    for f in H.glob('deep_n9_cross_seed_fano*.jsonl'):
        if f.name.endswith('before_maxmode_fix.jsonl'):continue
        for l in f.read_text().splitlines():
            try:u=json.loads(l)
            except json.JSONDecodeError:continue
            if u.get('candidates')==[]:closed.add(key(u))
    G=H/'joint_three_C3_10_0_202619.jsonl';three=set()
    if G.exists():
        for l in G.read_text().splitlines():
            try:d=json.loads(l)
            except json.JSONDecodeError:continue
            if d['solution'] is not False:continue
            f=H/f"local_outer_joint_three_proof_C3_{d['mask']}_drat.log"
            if f.exists() and 's VERIFIED' in f.read_text():three.update(d['orbit'])
    O={}
    for name in ('C3','C4','C5','KM47'):
        D=json.loads((H/f'deep_removals_types_{name}_n9.json').read_text())
        prefix=f'deep_removals_{name}_n9_postcodim1_masks_local_outer_mod4_0_201_verified_orbits'
        A=json.loads((H/(prefix+'.json')).read_text());X=set(A['not_blocked'])
        C=Counter();unresolved=set();n=0
        C['outer']=A['counts']['blocked']
        a=H/(prefix+'_joint80000.json')
        if a.exists():
            W=set(json.loads(a.read_text())['not_blocked']);assert W<=X;C['joint_within']+=len(X-W);X=W
        if name=='C3':
            C['joint_across']+=len(three&X);X-=three
        for i,d in enumerate(D):
            U=set(d['masks'])&X
            if not U:continue
            k=key(d)
            if k in closed and max(d['rank_type'])==7:
                C['binary_gadget']+=len(U);continue
            FS=[H/f'rank47_local_exact_{name}_n9_{i}_s{p}.json' for p in (0,1)]
            if any(f.exists() and json.loads(f.read_text())['result'] is False for f in FS):
                C['exact_disjoint_sat']+=len(U);continue
            unresolved|=U;n+=1
        total=sum(len(d['masks']) for d in D)
        assert sum(C.values())+len(unresolved)==total
        C['remaining']=len(unresolved)
        print(name,len(D),dict(C),'remaining types',n,flush=True)
        O[name]={'total':total,'counts':C,'remaining_types':n,'remaining_masks':sorted(unresolved)}
    (H/'deep_n9_cross_checkpoint.json').write_text(json.dumps(O,separators=(',',':'))+chr(10))
if __name__=='__main__':main()
