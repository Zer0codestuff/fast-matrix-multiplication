"""Exact countermodel to a rank-vs-Hamming-weight LP approach, not a tensor witness."""
from binary425_D164_rank_metric_hamming_lp import rank
from collections import Counter
import json
from pathlib import Path
C=Counter()
f=(0,1,2,3,3)
g=[0]*32
for y in range(32):
    for j in range(5):
        if y>>j&1:g[y]^=f[j]
for z in range(1<<20):
    y=[(z>>(5*i))&31 for i in range(4)]
    w=z.bit_count()+sum(q.bit_count()%2 for q in y)+(g[y[0]]^g[y[1]]^g[y[2]]^g[y[3]]).bit_count()
    r=rank(z)
    assert w>=2*r
    C[r,w]+=1
assert C[1,2]==8 and sum(C.values())==1<<20
A={'code_length':26,'code_dimension':20,'matrix_shape':[4,5],'rows_verified':sum(C.values()),'weight_two':C[1,2],'weights':[[i,j,n]for (i,j),n in sorted(C.items())]}
print({k:v for k,v in A.items()if k!='weights'},flush=True)
Path('binary425-D168-even-row-rank-metric-control.json').write_text(json.dumps(A,indent=2)+'\n')
