"""Independent exact Strassen routing/leaf-price proof at 51×62×62."""
from pathlib import Path
from itertools import product
from collections import defaultdict
from math import comb
import json
# Indexed by (outer row, outer inner edge), (outer inner edge, outer column),
# (outer column, outer row) respectively.
A=[{(0,0):1,(1,1):1},{(1,0):1,(1,1):1},{(0,0):1},{(1,1):1},{(0,0):1,(0,1):1},{(1,0):1,(0,0):-1},{(0,1):1,(1,1):-1}]
B=[{(0,0):1,(1,1):1},{(0,0):1},{(0,1):1,(1,1):-1},{(1,0):1,(0,0):-1},{(1,1):1},{(0,0):1,(0,1):1},{(1,0):1,(1,1):1}]
C=[{(0,0):1,(1,1):1},{(0,1):1,(1,1):-1},{(1,0):1,(1,1):1},{(0,0):1,(0,1):1},{(0,0):-1,(1,0):1},{(1,1):1},{(0,0):1}]
def rank_L(d,k):
  return (8*d**3+54*d*d+76*d+9)//3-2*d*d-6*d-k*(8*d+k)-2*comb(k,3)-1-k-1-(d+k-3)-1
R=[(26,25),(31,31),(31,31)]
T=defaultdict(int);res=[]
for j,(a,b,c) in enumerate(zip(A,B,C,strict=True)):
    for (x,u),(y,v),(z,w) in product(a.items(),b.items(),c.items()):T[x,y,z]+=u*v*w
    U=(a,b,c);K=[min(max(R[h][i]for i,j in U[h]),max(R[h][j]for i,j in U[(h-1)%3]))for h in range(3)]
    aq=rank_L(15,30-K[0])
    res.append(dict(product=j+1,source_rows=sorted({i for i,j in a}),target_rows=sorted({j for i,j in c}),local_shape=K,chosen_rank_bound=aq))
assert {k:v for k,v in T.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(range(2),repeat=3)}
assert [x['local_shape'][0]for x in res]==[26,25,26,25,26,25,26]
s=sum(x['chosen_rank_bound']for x in res);assert s==86133
Z=dict(shape=(51,62,62),outer='Strassen rank7 exact',outer_coefficients=64,partitions=R,rank=s,terms=res,leaf_conditional_on_prior_E51_exact_formula_and_artifacts=True)
Path('audit_B_E51_51x62x62_composition_result.json').write_text(json.dumps(Z,indent=2)+'\n');print(Z,flush=True)
