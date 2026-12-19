#!/usr/bin/env python3
"""Transfer completed pilot obstructions by exact native-term tensor isomorphism."""
from pair49_shrink import *
from deep_removals_types_match import profile,relation_iso
from deep_n10_cross_seed_replay import certify

if __name__=='__main__':
    A=json.loads((H/'pair49_deep_removals_classified_n14.json').read_text())
    key=lambda d:tuple(map(tuple,d['relations']))
    J={key(d):i for i,d in enumerate(A)};assert len(J)==len(A)
    owners={m:i for i,d in enumerate(A) for m in d['masks']}
    assert len(owners)==sum(len(d['masks']) for d in A)
    hit=Counter()
    for prefix in ('local_fano','high_koszul'):
        q=H/f'pair49_n14_{prefix}.jsonl';done=set()
        if q.exists():
            for l in q.read_text().splitlines():
                try:x=json.loads(l)
                except json.JSONDecodeError:continue
                if prefix=='local_fano' and (x['status']!='complete' or x.get('local')):continue
                if prefix=='high_koszul' and not x['proved_no_binary']:continue
                done.add(x['type'])
        with q.open('a') as f:
          for p in sorted(H.glob(f'pair49_n14_{prefix}_pilot*.jsonl')):
            tag=p.stem.split('_pilot',1)[1]
            B=json.loads((H/f'pair49_deep_removals_classified_n14_pilot{tag}.json').read_text())
            for l in p.read_text().splitlines():
              try:u=json.loads(l)
              except json.JSONDecodeError:continue
              if prefix=='local_fano' and (u['status']!='complete' or u['local']):continue
              if prefix=='high_koszul' and not u['proved_no_binary']:continue
              i=u['type'];d=B[i];ix=key(d);j=owners[d['masks'][0]];e=A[j]
              if j in done:continue
              assert all(owners[m]==j for m in d['masks'])
              jx=key(e)
              if ix==jx:
                  assert d['rank_type']==e['rank_type'] and d['terms']==e['terms']
                  cert=None
              else:
                  perm=relation_iso(ix,jx,14)
                  assert perm is not None
                  m,routes=certify(d,e,perm)
                  cert={'terms':perm,'modes':m,'maps':routes}
                  hit['changed_coordinate_chart']+=len(e['masks'])
              u.update(type=j,pilot_type=i,pilot_tag=tag,pilot_isomorphism=cert)
              if prefix=='local_fano':u['weight']=len(e['masks'])
              else:u['masks']=e['masks']
              print(json.dumps(u,separators=(',',':')),file=f,flush=True)
              hit[prefix]+=len(e['masks']);done.add(j)
    print(dict(hit),flush=True)
