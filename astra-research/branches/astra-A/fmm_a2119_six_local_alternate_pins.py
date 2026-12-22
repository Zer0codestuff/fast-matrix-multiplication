#!/usr/bin/env python3
'''Independent sparse Gaussian verification of alternate pin pivots.'''
from pathlib import Path
from collections import Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test,check
from fmm_a2104_quad_five_singleton_exact import rank
p,F=next(load());F=list(map(enc,F));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));R=json.load(open('FMM-A2115-six-crossing-actual-subtotals-result.json'));J=json.load(open('FMM-A2118-direct-six-local-checks-result.json'));P=E['packets'];assert p==E['source']==J['source']==R['source'];fails={tuple(I)for I,r,d,c in J['rows']if not c}
O=[]
for I,Q,D,r in R['rows']:
    if tuple(I) not in fails:continue
    A=[F[j]for i in I for j in P[i]];T=list(range(len(A)));walk=[]
    while True:
        good=None
        for i in T[::-1]:
            goodaxes=[h for h in range(3) if rank([A[j][h]for j in T if j!=i])<rank([A[j][h]for j in T])]
            if len(goodaxes)>=2:good=i;break
        if good is None:break
        T.remove(good);walk.append([good,goodaxes])
    a,d=compact(tensor([A[j]for j in T]));res=check(a,d,len(T));assert res
    O.append([I,walk,T,res]);
print('alternate pin replays',len(O),'rank-tight',sum(bool(x[-1])for x in O),flush=True)
Path('FMM-A2119-six-local-alternate-pins-result.json').write_text(json.dumps(dict(source=p,rows=O))+'\n')
