#!/usr/bin/env python3
"""Carry certified depleted direction sets and co-location edges into exact CP SAT."""
from local_koszul_bounds import *

def main(args):
    F=json.loads((H/'pair49_n13_deep_prepass_lineonly.json').read_text())
    W={}
    for l in (H/'pair49_n13_deep_eligible_peeling_lineonly.jsonl').read_text().splitlines():
        try:u=json.loads(l)
        except json.JSONDecodeError:continue
        W[u['type']]=u
    for i in args.ids:
        u=F['types'][i];R=u['rank_type'];T=u['terms'];x=u['certificate']
        assert x['lower']==12
        if i in W:
            y=W[i]
            assert u['masks']==y['masks'] and y['shape']==R
            x['banned_directions']={m:sorted(set(L)-set(y['remaining'][m])) for m,L in y['initial'].items()}
            x['pair_cuts']=y['rankdata']
        for q,(m,k,rep,D) in enumerate(x['substitution']):
            if len(D)==(1<<R[m])-1:continue
            for v in range(1,1<<R[m]):
                if str(v) in D:continue
                P,Q=projected(T,R,m,[v]);D[str(v)]=threshold_bound(P,Q,12,m)
            x['substitution'][q]=[m,sum(h[0]<12 for h in D.values()),all(h[0]>=11 for h in D.values()),D]
        print(i,[(m,k,r) for m,k,r,D in x['substitution']],{m:len(d) for m,d in x.get('banned_directions',{}).items()},len(x.get('pair_cuts',[])),flush=True)
    (H/'pair49_n13_deep_last_bounds.json').write_text(json.dumps(F,separators=(',',':'))+chr(10))
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('ids',type=int,nargs='+');main(a.parse_args())
