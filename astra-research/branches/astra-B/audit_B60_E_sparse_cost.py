"""Recount the uniform linear cost of E's two exact sparse pivots after B60."""
from collections import Counter
from pathlib import Path
import json
from sympy import Matrix, sympify

HERE=Path(__file__).resolve().parent
P=HERE.parent/'astra-E'/'E20-B1-symbolic-extra-pair-kernels.json'
D=json.loads(P.read_text())
assert len(D['relations'])==2 and all(r['mode']==1 and not r['poles'] for r in D['relations'])
rels=[{(t[0],tuple(t[1]),t[2]):sympify(w) for t,w in a['raw_weight_absorbed_relation']} for a in D['relations']]
pivots=[('boundary',(1,),8),('boundary',(1,),11)]
M=Matrix([[C.get(t,0) for t in pivots] for C in rels]);G=M.inv();H=Counter()
for t in sorted(set().union(*rels)-set(pivots)):
    w=tuple(int(-sum(G[l,k]*rels[k].get(t,0) for k in range(2))) for l in range(2))
    exact=tuple(-sum(G[l,k]*rels[k].get(t,0) for k in range(2)) for l in range(2))
    assert tuple(w)==exact and w in ((1,0),(-1,0),(0,1),(0,-1),(1,1),(-1,-1))
    e=len({v for v in t[1] if v>=6});assert e<=1
    H[(e,w)]+=1
nn=[sum(v for (e,w),v in H.items() if e==h) for h in (0,1)]
assert nn==[30,10]
assert all(e==0 for (e,w),v in H.items() if w[0] and w[1])
# Share P0+P1 once, then add/sub one signal per changed factor.
B=dict(source=P.name,pivot_matrix=[list(map(str,q)) for q in M.tolist()],
    delta_histogram=[(e,list(w),n) for (e,w),n in sorted(H.items())],terms_updated='10*m+30',
    shared_precompute=1,extra_nonunit_scales=0,extra_linear='10*m+31',
    combined_rank='R-60*d-5',combined_linear='7*r-d**3+42*d**2+891*d-80')
(HERE/'B60-E-SPARSE-UNIFORM-COST.json').write_text(json.dumps(B,indent=2)+'\n')
print(B)
