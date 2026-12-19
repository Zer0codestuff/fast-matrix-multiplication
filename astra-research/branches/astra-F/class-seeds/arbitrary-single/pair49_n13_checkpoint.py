#!/usr/bin/env python3
"""Union all exact radius-13 obstructions without double counting."""
from pair49_shrink import *

def lines(p):
    if p.exists():
        for l in p.read_text().splitlines():
            try:yield json.loads(l)
            except json.JSONDecodeError:continue

def main():
    F=json.loads((H/'pair49_deep_removals_classified_n13_unpeeled.json').read_text())
    W=json.loads((H/'pair49_deep_removals_0_n13_split_drop.json').read_text())
    universe={u for d in F for u in d['masks']}
    assert sum(len(d['masks']) for d in F)==len(universe)==11720
    peeled={x[0] for x in W['closed']}
    assert not (peeled&universe) and len(peeled)+len(universe)==W['tested']==461558
    R=Counter();J=set()
    def put(s,V):
        if not V:return
        x=set(V)
        assert not (x-universe)
        R[s]+=len(x-J);J.update(x)
    for x in lines(H/'pair49_n13_local_fano.jsonl'):
        if x['status']=='complete' and not x['local']:put('quotient_three',F[x['type']]['masks'])
    for p in [H/'pair49_n13_deep_prepass_bounded.json',H/'pair49_n13_deep_prepass_lineonly.json']:
      if p.exists():
        for d in json.loads(p.read_text())['types']:
            if d['proved_no_binary']:put('koszul_prepass',d['masks'])
    for d in lines(H/'pair49_n13_high_koszul.jsonl'):
        if d['proved_no_binary']:put('koszul_high',d['masks'])
    for d in lines(H/'pair49_n13_deep_eligible_peeling_lineonly.jsonl'):
        if d['closed']:put('degree_peeling',d['masks'])
    for p in list(H.glob('pair49_n13_deep_exact_*.json'))+list(H.glob('pair49_n13_deep_atoms_*.json')):
        d=json.loads(p.read_text())
        if d.get('result') is False:put('exact_cp_or_atoms_SAT',d['old_masks'])
    g=H/'pair49_n13_deep_iso_targets.json'
    if g.exists():
      for d in json.loads(g.read_text())['types']:
        if d['proved_no_binary']:put('koszul_prepass',d['masks'])
    p=H/'pair49_n13_tensor_iso_replay.json'
    if p.exists():
      for d in json.loads(p.read_text()):
        assert d['verified_all_coefficients']
        a=F[d['source']]['masks'];b=F[d['target']]['masks']
        if set(a)<=J:put('intrinsic_transfer',b)
        if set(b)<=J:put('intrinsic_transfer',a)
    K=universe-J
    u={'censused':W['tested'],'peeled':len(peeled),'case_closures':R,'additional_closed':len(J),'remaining':len(K),
       'remaining_by_shape':sorted(Counter(tuple(d['rank_type']) for d in F for x in d['masks'] if x in K).items()),
       'remaining_types':sum(any(x in K for x in d['masks']) for d in F)}
    print(u,flush=True)
    (H/'pair49_n13_checkpoint.json').write_text(json.dumps({'counts':u,'remaining_masks':sorted(K)},separators=(',',':'))+chr(10))

if __name__=='__main__':main()
