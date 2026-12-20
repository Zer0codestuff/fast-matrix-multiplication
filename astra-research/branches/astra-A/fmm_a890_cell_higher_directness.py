"""Measure multiway physical-cell directness by exact Q and independent F2 ranks."""
from itertools import combinations
import json
from pathlib import Path
import flint
def r2(A):
    B={}
    for v in A:
        x=sum((z&1)<<i for i,z in enumerate(v))
        while x:
            m=x.bit_length()-1
            if m not in B:B[m]=x;break
            x^=B[m]
    return len(B)
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
out=[]
for k in range(1,6):
    for J in combinations(range(len(C)),k):
        L=[l for j in J for l in C[j]['slots']]
        T=[[F[s][l]for l in L]for s in ('u','v','w')]
        d=[flint.fmpz_mat(u).rank()for u in T];e=[r2(u)for u in T]
        I=[6*k,9*k,6*k]
        assert all(y<=x<=z for x,y,z in zip(d,e,I))
        out.append(dict(cells=J,Q=d,F2=e,direct_Q=d==I,direct_F2=e==I,defects_Q=[x-y for x,y in zip(I,d)]))
    print(k,{(tuple(r['Q']),tuple(r['F2'])) for r in out if len(r['cells'])==k})
with Path('FMM-A890-cell-higher-directness.json').open('x')as f:
    json.dump(out,f,indent=2);f.write('\n')
