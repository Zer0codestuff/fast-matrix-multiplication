"""Exact nonzero Pfaffians without any sparse selection: all 16 normal slot sign masks."""
from pathlib import Path
from itertools import product,combinations,permutations
import numpy as np
from sympy import Matrix
from fmm_ballard_c4_involution import base
import argparse,json
P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
V=np.array(base()[1]).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=int)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
S=np.array([sum(np.einsum('i,j,k->ijk',u[i],u[j],u[k]) for i,j,k in permutations(range(3))) for u in U])
E=np.eye(9,dtype=int)
P0=[E[i] for i in range(9)]+[E[i]+E[j] for i,j in combinations(range(9),2)]
I,J,K,L=np.array(list(combinations(range(9),4))).T
out=[]
for sg in product(range(2),repeat=4):
    T=T0+np.einsum('i,iabc->abc',sg,S)
    M=[np.einsum('i,ijk->jk',x,T) for x in P0]
    c=None
    for i,j in combinations(range(len(M)),2):
        X=M[i]@B@M[j]-M[j]@B@M[i]
        F=X[I,J]*X[K,L]-X[I,K]*X[J,L]+X[I,L]*X[J,K]
        ss=np.flatnonzero(F)
        if len(ss):
            p=ss[0];c=dict(x=P0[i].tolist(),y=P0[j].tolist(),indices=[int(v[p]) for v in (I,J,K,L)],pfaffian=int(F[p]))
            break
    out.append(dict(orientation=sg,witness=c))
Path(a.out).write_text(json.dumps(out,indent=2))
print('normal masks excluded',sum(z['witness'] is not None for z in out),'/ 16')
