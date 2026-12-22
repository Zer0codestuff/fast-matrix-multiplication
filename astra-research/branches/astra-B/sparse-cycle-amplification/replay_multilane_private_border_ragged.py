#!/usr/bin/env python3
from random import Random
from itertools import product
from pathlib import Path
import json
rng=Random(91111)
profiles=[(1,2),(4,1,1,6),(3,3,3),(8,1,2,4,8),(1,), (72,1,1)]
profiles += [tuple(rng.randrange(1,17) for _ in range(k)) for k in range(1,21) for _ in range(5)]
checks={'profiles':len(profiles),'diag':0,'unwrapped_survivors':0,'high_wrap_guards':0}
for w in profiles:
    w=sorted(w); k=len(w)
    delta=[]
    for v in w:delta.append(max(v-1,delta[-1]+1) if delta else v-1)
    r=1+delta[-1]
    assert r==max(sum(v>=s for v in w)+s-1 for s in range(1,w[-1]+1))
    L=delta[-1]**2+2*delta[-1]*(w[-1]-1)+1
    for i,a in product(range(k),repeat=2):
        for l,m in product(range(w[i]),repeat=2):
            pa=delta[i]-(w[i]-1)+l
            pb=w[i]-1-m
            v=delta[a]**2-delta[i]**2-2*delta[i]*(l-m)
            checks['diag']+=1
            if pa+pb>=r:
                assert v+L>0
                checks['high_wrap_guards']+=1
            elif pa+pb==delta[a]:
                assert v==(delta[a]-delta[i])**2 and (v==0)==(a==i and l==m)
                checks['unwrapped_survivors']+=int(v==0)
assert checks['unwrapped_survivors']==sum(sum(w) for w in profiles)
Path(__file__).with_name('MULTILANE-PRIVATE-BORDER-RAGGED-OPTIMUM-REPLAY.json').write_text(json.dumps(checks,indent=2)+'\n')
print(json.dumps(checks,indent=2))

