"""Find unaffected exact commutator minors when a subset of tetrahedral orbit slots may change."""
import argparse,json
from itertools import product,combinations
from pathlib import Path
import numpy as np
from sympy import Matrix
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=Matrix(np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()].tolist())
T=[Matrix(T0[i].tolist()) for i in range(9)]
def slice(x):return sum((v*T[i] for i,v in enumerate(x)),Matrix.zeros(9))
def K(u,v):
 A=slice(u);C=slice(v)
 return A*B*C-C*B*A
out=[]
for d in range(1,4):
 for slots in combinations(range(4),d):
    Q=Matrix(V[[11+i for i in slots]].reshape(3*d,9).tolist())
    # Remove the central identity direction, which commutes with every slice.
    Z=Q.col_join(Matrix([[1,0,0,0,1,0,0,0,1]])).nullspace()
    best=0;witness=None
    for A,C in combinations(Z,2):
        N=K(A,C);r=N.rank()
        if r>best:
            best=r;witness=dict(x=list(map(str,A)),y=list(map(str,C)))
            for p,q,u,v in combinations(range(9),4):
                z=N[p,q]*N[u,v]-N[p,u]*N[q,v]+N[p,v]*N[q,u]
                if z:
                    witness.update(pfaffian_indices=[p,q,u,v],pfaffian=str(z));break
    out.append(dict(slots_allowed_to_change=list(slots),intersection_dimension=len(Z),max_tested_commutator_rank=best,witness=witness))
Path(a.out).write_text(json.dumps(out,indent=2));print([(r['slots_allowed_to_change'],r['max_tested_commutator_rank']) for r in out])
