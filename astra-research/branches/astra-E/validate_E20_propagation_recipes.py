"""Recompute ranks and dimension permutations for the exported closure trees."""
from itertools import permutations,product
from pathlib import Path
import json,sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'astra-D'))
import audit_E_scope as D
from audit_E20_propagation import seeds,NEW

def process(x,N):
    shape=tuple(x['shape'])
    if 'source' in x:
        source=x['source'];r=x['count']
        if source=='naive':
            from math import prod
            assert r==prod(shape)
            return r,dict(x)
        if r is not None:
            assert D.tables[source][shape]==r
            return r,dict(x)
        candidates=[(v,K) for K,v in D.tables[source].items() if tuple(min(a,N) for a in K)==shape]
        r,K=min(candidates)
        return r,dict(shape=shape,op='crop',orientation=[K],leaves=[dict(source=source,shape=K,count=r)])
    Y=[process(y,N) for y in x['leaves']];V=[u for r,u in Y];R=[r for r,u in Y];op=x['op']
    shapes=[v['shape'] for v in x['leaves']]
    if op=='crop':
        assert all(a<=b for a,b in zip(shape,shapes[0]));orientation=shapes
    else:
        def goal(f,g):
            if op=='product':return tuple(a*b for a,b in zip(f,g))==shape
            return any(f[k]+g[k]==shape[k] and all(f[i]==g[i]==shape[i] for i in range(3) if i!=k) for k in range(3))
        orientation=next((a,b) for a,b in product(map(tuple,permutations(shapes[0])),map(tuple,permutations(shapes[1]))) if goal(a,b))
        if op=='product':R=[R[0]*R[1]]
    return sum(R),dict(shape=shape,op=op,orientation=orientation,leaves=V)

if __name__=='__main__':
    M=int(sys.argv[1]);D.tables[NEW]=seeds(M);data=json.load(open(HERE/f'E20-full-propagation-cap{M}.json'));results=[]
    for o in data['improvements']:
        r,tree=process(o['provenance'],M);assert r==o['with_E20'],(o,r,tree)
        if len(results)<15:results.append(dict(shape=o['shape'],rank=r,old=o['prior'],recipe=tree))
    (HERE/f'E20-checked-composition-cap{M}.json').write_text(json.dumps(dict(checked=len(data['improvements']),representative_recipes=results),indent=2))
    print(M,'validated',len(data['improvements']),'ranks plus orientation permutations',flush=True)
