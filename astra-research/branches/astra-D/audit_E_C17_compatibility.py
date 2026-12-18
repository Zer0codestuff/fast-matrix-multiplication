"""Cross-check C's 5-to-4 bridge after E5/E6 and inspect E12/E6 suppression interactions."""
from pathlib import Path
from itertools import product
from collections import Counter
import json
from audit_E_six_sum import S,T,C,E,D,Cut,axis,coord,mode,types_for,tagify
# Importing the six-cut audit fills the exact sum-based cuts and verifies all its zeros.
keys={z:('boundary',(2,),z) for z in [0,14,15,16,23]}
trans=[
    (2, {14:1,16:-1}),
    (2, {15:1,23:-1}),
    (2, {14:1,15:-1,0:-1}),
    (1, {14:1,16:-1,0:-1}),
    (0, {14:1,16:2,15:1,23:1})
]
R=[]
for level in (2,5,6):
    info=[]
    for ax,Coeff in trans:
        V=types_for(keys[0],ax) if level==6 else list(S.coords(keys[0],ax,level))
        checked=[]
        for u,v in V:
            G=sum((S.co(level,ax,keys[j],u,v)*k for j,k in Coeff.items()),S.zero)
            if G:checked.append((u,v,str(G)))
        info.append(dict(axis=ax,rule=Coeff,checked=len(V),bad=len(checked),first=checked[:2]))
    R.append(dict(cuts=level,rules=info,all_zero=not any(q['bad'] for q in info)))
    print(R[-1],flush=True)
posts=json.load(open(E/'five-cut-symbolic-relations.json'))
postdrops=json.load(open(E/'five-cut-relations-m9.json'))['relations']
from audit_E_six_sum import axis
after6={S.decode(tagify(tag)):j for tag,j,cnt in C['candidate_deaths']}
any_changed=[];resurrect_possible=[];drop_overlap=[]
for p in posts:
    if 'merge' in p:
        ax=1;drop,keep=(tuple((t[0],tuple(t[1]),t[2])) for t in p['merge']); affected={keep}
        drops={drop}
    else:
        ax=p['factor'];affected={tuple((t[0],tuple(t[1]),t[2])) for t,x in p['relation'] if x not in ('0','0/1')}
        drops={S.decode(tagify(t)) for t in postdrops[p['stage']]['drop_symbols']}
    any_changed.extend((ax,t) for t in keys.values() if t in affected or t in drops)
    resurrect_possible.extend((ax,t) for t in affected if after6.get(t)==ax)
    drop_overlap.extend(t for t in drops if t in after6)
res=dict(earlier_dropped_boundary=sorted(set(keys.values())&set(after6)),modified_boundary_by_E12=any_changed,
    potential_E6_resurrections=resurrect_possible,drop_overlap=drop_overlap,levels=R)
(D/'audit_E_C17_compatibility_result.json').write_text(json.dumps(res,indent=2)+'\n')
print({k:v for k,v in res.items() if k!='levels'},flush=True)
