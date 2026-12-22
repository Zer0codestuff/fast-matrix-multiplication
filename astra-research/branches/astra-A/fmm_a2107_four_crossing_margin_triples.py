#!/usr/bin/env python3
'''All 5-packet rank-one line assignments of dimensions <=3 in three modes.'''
from pathlib import Path
from itertools import product
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2103_quad_crossing_native_circuits import bx
from fmm_a2104_quad_five_singleton_exact import rank

source,F=next(load());J=json.load(open('FMM-A2105-quad-crossing-native-five-overcovers.json'));C=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==J['source']==C['source']
B=[]
for m in range(3):
    L=[]
    for G,Q in zip(C['packets'],C['bases']):
        H={0}
        for j in Q[m][0]:
            x=bx(F[G[j]][m]);H|={v^x for v in H}
        L.append(sorted(H-{0}))
    B.append(L)
S=[{tuple(T) for T,R in C0 if len(T)==3} for C0 in J['C']]
assert not any(S[i]&S[j] for i,j in [(0,1),(0,2),(1,2)])
data=[]
for T in J['all_modes']:
    nums=[sum(1 for L in product(*(B[m][i]for i in T)) if rank(L)<=3)for m in range(3)]
    if all(nums):print('SURVIVING',T,nums,flush=True)
    data.append((T,nums))
print('5-packet overcovers',len(data),'line realizable in 3 modes',sum(all(N)for T,N in data), '3-set shared by two modes',0)
Path('FMM-A2107-four-crossing-margin-triples-result.json').write_text(json.dumps(dict(source=source,overcovers=data,matching_triangles=[])))
