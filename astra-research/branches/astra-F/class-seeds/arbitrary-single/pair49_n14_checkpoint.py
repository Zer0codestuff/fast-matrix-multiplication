#!/usr/bin/env python3
"""Union radius-14 certificates and reconcile pilot masks with the live census."""
from pair49_shrink import *

def lines(p):
    if not p.exists():return
    for line in p.read_text().splitlines():
        try:yield json.loads(line)
        except json.JSONDecodeError:continue

def main():
    q=H/'pair49_deep_removals_0_n14.txt';complete=q.exists()
    if not complete:q=H/'pair49_deep_removals_0_n14_unpeeled.partial.txt'
    raw=q.read_bytes()
    # Do not interpret a partial final number as a mask.
    if not raw.endswith(b'\n'):raw=raw[:raw.rfind(b'\n')+1]
    Q=[t.split() for t in raw.splitlines()];assert all(len(p)==4 for p in Q)
    ALL=[int(t[0]) for t in Q];universe=set(ALL)
    assert len(ALL)==len(universe) and all(t.bit_count()==14 for t in ALL)
    cats=Counter();seen=set();positive=[]
    def put(s,V):
        x=set(V);assert x<=universe
        cats[s]+=len(x-seen);seen.update(x)
    for fname,label in [('local_fano','Fano'),('high_koszul','high_Koszul')]:
      for p in sorted(H.glob(f'pair49_n14_{fname}*.jsonl')):
        tag=p.stem.split(fname,1)[1]
        A=json.loads((H/f'pair49_deep_removals_classified_n14{tag}.json').read_text())
        for d in lines(p):
          j=d['type'];V=A[j]['masks']
          if fname=='local_fano':
            if d['status']!='complete':continue
            if d['local']:positive.append((p.name,j));continue
            assert d['weight']==len(V)
          else:
            assert d['masks']==V
            if not d['proved_no_binary']:continue
          put(label,V)
    transfers=[]
    for p in sorted(H.glob('pair49_n14_low_prepass*.json')):
      for d in json.loads(p.read_text())['types']:
        if not d['proved_no_binary']:continue
        reason=d.get('certificate',{}).get('transferred_same_relation_class')
        if reason:transfers.append((d['masks'],reason))
        else:put('low_Koszul',d['masks'])
    for p in sorted(H.glob('pair49_n14_deep_eligible_peeling*.jsonl')):
      for d in lines(p):
        if d['closed']:put('peeling',d['masks'])
    for p in sorted(H.glob('pair49_n14_same_mode_plane*.jsonl')):
      for d in lines(p):
        if not d['closed']:continue
        f=H/d['DRAT_verified'];assert f.exists() and 's VERIFIED' in f.read_text()
        put('same_mode_plane_DRAT',d['masks'])
    for p in sorted(list(H.glob('pair49_n14_deep_exact_*.json'))+list(H.glob('pair49_n14_deep_atoms_*.json'))):
        d=json.loads(p.read_text())
        if d.get('result') is False:put('exact_CP',d['old_masks'])
        if d.get('result') is True:positive.append((p.name,d.get('deep_type')))
    F0=H/'pair49_dps_n14_projected_weight_code.json'
    if F0.exists():
        for d in json.loads(F0.read_text())['types']:
            if d['closed']:put('projected_weight_code',d['masks'])
    for d in lines(H/'pair49_dps_n14_low_multirank.jsonl'):
        if d.get('models'):
            positive.append(('multi-rank low atlas',d['type']))
        if not d['closed']:continue
        X=d['rank_records'];assert [x['rank'] for x in X]==list(range(d['interval_start'],14))
        assert all(x.get('reason') for x in X)
        for x in X:
            if x['reason']=='plane_DRAT':
                f=H/x['same_mode']['DRAT_verified'];assert f.exists() and 's VERIFIED' in f.read_text()
        put('all_low_ranks',d['masks'])
    for V,source in transfers:
        assert set(source)<=set(V) and any(m in seen for m in source)
        put('low_relation_transfer',V)
    full=H/'pair49_deep_removals_classified_n14.json'
    if complete and full.exists():
        F=json.loads(full.read_text());owner={}
        for i,d in enumerate(F):
            for m in d['masks']:
                assert m not in owner
                owner[m]=i
        assert set(owner)==universe
        covered={owner[m] for m in seen}
        for i in covered:put('same_relation_type',F[i]['masks'])
    K=universe-seen
    pilots=[(n,len(set(ALL[:n])-seen)) for n in (4183,10183) if len(ALL)>=n]
    # The stream is lexicographic in positions, not integer-mask value.
    prev=-1;earlier=0
    for j,b in enumerate(bits(ALL[-1])):
        for i in range(prev+1,b):earlier+=math.comb(48-i,13-j)
        prev=b
    C={'complete_census':complete,'visited_lower_bound':earlier+1,'total':math.comb(49,14),
       'unpeeled_masks_read':len(ALL),'census_closed_or_pilot_proved':dict(cats),'pilot_prefix_pending':pilots,
       'unpeeled_proved':len(seen),'unpeeled_remaining':len(K),'positive_records':positive,
       'remaining_prefix_masks':sorted(K&set(ALL[:10183])),
       'proved_masks':sorted(seen)}
    if complete:
      p=H/'pair49_deep_removals_0_n14_peel.log';S=p.read_text()
      if S:C['enumerator_stderr']=S
    print({k:v if k!='proved_masks' else len(v) for k,v in C.items()},flush=True)
    f=H/'pair49_n14_checkpoint.json';tmp=f.with_suffix('.tmp')
    tmp.write_text(json.dumps(C,separators=(',',':'))+chr(10));tmp.replace(f)
if __name__=='__main__':main()
