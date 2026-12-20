#!/usr/bin/env python3
"""Independent matched controls: the same retained coordinates and same dyad elimination without exterior fills."""
from exterior_compile import *

if __name__=='__main__':
    A=set()
    for file in map(Path,sys.argv[1:]):
        parents={}
        for l in file.read_text().splitlines():
            d=json.loads(l)
            if 'parents'in d:
                f=Path(d['source']);parents[f.name]=f
                continue
            V=d.get('verified',{})
            if not all(k in V for k in ('core','witness','reduced')):continue
            f=parents[d['source']];key=(f,tuple(map(tuple,V['core'])))
            if key in A:continue
            A.add(key);source,T=import_seed(f);n=d['target'];K=V['core']
            R=literal(T,slices(source,n,K,((),(),()),T));e.verify((n,)*3,R)
            W,C=e.reduction(R,(n,)*3);e.verify((n,)*3,W)
            print(json.dumps(dict(source=f.name,size=n,core=K,literal_raw=len(R),literal_after_same_elimination=len(W),filled_after_same_elimination=V['reduced'],brent_each=n**6,witness=V['witness']),sort_keys=True),flush=True)
