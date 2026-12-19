#!/usr/bin/env python3
"""Exact local relation-code quotient of the deep census, after verified seed isotopies."""
from local_outer_mod4_obstruction import *
from deep_removals_types import one as canonical
from seed_removal_types import span_basis,coord
def main(n,name):
    S=read(name)
    source=H/f'deep_removals_{name}_n{n}_postcodim1_masks.txt'
    raw=[tuple(map(int,l.split())) for l in source.read_text().splitlines()]
    W,R=orbits([l[0] for l in raw],name);A0={};counts=Counter()
    sig={l[0]:tuple(sorted(l[1:])) for l in raw};assert len(sig)==len(raw)
    print('orbits',len(W),'masks',len(raw),'group',len(R),flush=True)
    t0=time.monotonic();P=H/f'deep_removals_types_{name}_n{n}_orbits.json'
    cp=P.with_suffix('.journal.jsonl');prior={}
    if cp.exists():
        for l in cp.read_text().splitlines():
            try:j,Q,t=json.loads(l)
            except json.JSONDecodeError:continue
            prior[j]=(tuple(map(tuple,Q)),t)
    with cp.open('a') as f:
      for j,(p,orb) in enumerate(W):
        assert len({sig[q] for q in orb})==1
        J=tuple(bits(p));assert len(J)==n
        if p in prior:k,t=prior[p]
        else:
            codes=tuple(sorted(span_basis([S[i][m] for i in J]) for m in range(3)))
            assert tuple(sorted(n-(len(x).bit_length()-1) for x in codes))==sig[p]
            k,t=canonical(codes,n)
            print(json.dumps((p,k,t),separators=(',',':')),file=f,flush=True)
        counts['canon_checks']+=t
        if k not in A0:A0[k]={'rank_type':[n-(len(x).bit_length()-1) for x in k],'relations':k,'terms':coord(k,n),'witness':(name,J),'masks':[]}
        A0[k]['masks'].extend(orb)
        counts['subsets']+=len(orb)
        if j%500==499:print(j+1,len(A0),dict(counts),round(time.monotonic()-t0,1),flush=True)
    V=[A0[k] for k in sorted(A0)]
    P.write_text(json.dumps(V,separators=(',',':'))+chr(10))
    print(name,n,'types',len(V),'counts',dict(counts),'rank types',dict(Counter(tuple(x['rank_type']) for x in V)),flush=True)
if __name__=='__main__':main(int(sys.argv[1]),sys.argv[2] if len(sys.argv)>2 else 'AT47')
