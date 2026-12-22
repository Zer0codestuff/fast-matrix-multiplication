#!/usr/bin/env python3
import json
from itertools import product,combinations
from pathlib import Path
from verify_C1160_octonion_local_compression import support, rank
from scout_C1161_octonion_six_site_torus import kos, weights

def lower(T):
    n=[len({p[i] for p in T}) for i in range(3)];best=0
    for i in range(3):
        for d,p in ((3,1),(4,1),(5,2),(6,2),(7,3)):
            if d>n[i]:continue
            a,b=kos(T,i,p,d,2 if d<n[i] else 1);best=max(best,(a+b-1)//b)
    return best

def delcut(S,C):return {p for p in S if all(p[i]!=x for i,x in C)}

if __name__=='__main__':
    S={p for i in range(1,7) for p in support(i)}
    ss=[];pp=[];tt=[];axis=list(product(range(3),range(7)))
    for C in combinations(axis,1):
        ll=lower(delcut(S,C));ss.append([C,ll]);
    for C in combinations(axis,2):
        ll=lower(delcut(S,C));pp.append([C,ll]);
    a=[z for z in ss if z[1]>=11];b=[z for z in pp if z[1]>=10]
    print('single excluded:',a,'pair count:',len(b),flush=True)
    for C in product(*[[(i,x) for x in range(7)] for i in range(3)]):
        ll=lower(delcut(S,C));tt.append([C,ll]);
    c=[z for z in tt if z[1]>=9]
    print('triple mixed count:',len(c),flush=True)
    Path('C-FMM-1166-SIX-SITE-PAIRED-SUBSTITUTIONS.json').write_text(json.dumps(dict(singles=ss,pairs=pp,triples_mixed=tt),indent=2)+'\n')
