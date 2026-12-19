"""Independent integer check of the nine-term universal curvature identity."""
from itertools import product,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from fmm_ballard_c4_involution import base
import json,argparse
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
V=np.array(base()[1]).reshape(23,3,9)
T0=np.zeros((9,9,9),dtype=np.int64)
for X,Y,Z in V[:11]:
 for i,j,k in product(range(9),repeat=3):
    T0[i,j,k]+=int(X[i])*int(Y[j])*int(Z[k])
W=[T0]
for Z in V[11:15]:
 for u in combinations_with_replacement(range(3),3):
    Q=np.zeros_like(T0)
    for r,s,t in set(permutations(u)):Q+=np.einsum('i,j,k->ijk',Z[r],Z[s],Z[t])
    W.append(Q)
f=json.loads(Path('C-FMM-150-rank9-curvature-span.json').read_text())
F=[(*z,int(s)) for z,s in f['exact_witness']]
p=[3*(i%3)+i//3 for i in range(9)]
def G(T,S):
    return sum(c*sum(int(T[i,k,m])*int(S[j,l,p[m]])-int(T[j,k,m])*int(S[i,l,p[m]])
                     for m in range(9)) for i,j,k,l,c in F)
assert G(T0,T0)==1
for i,j in combinations_with_replacement(range(41),2):
    if i==j==0:continue
    z=G(W[i],W[j])+(G(W[j],W[i]) if i!=j else 0)
    assert z==0,(i,j,z)
Z=dict(field='Z',monomials_verified=861,constant=G(T0,T0),terms=F)
Path(a.out).write_text(json.dumps(Z,indent=2));print(Z)
