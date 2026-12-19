"""Finite scan of regular orbit signs and choices of one pure-cube defect in each slot."""
import argparse,json
from itertools import product,combinations,permutations
from pathlib import Path
import numpy as np
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--samples',type=int,default=5);a=P.parse_args();p=a.prime
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
S=np.array([sum(np.einsum('i,j,k->ijk',u[i],u[j],u[k]) for i,j,k in permutations(range(3))) for u in U])
C=np.array([[np.einsum('i,j,k->ijk',v,v,v) for v in u] for u in U])
I,J,K,L=np.array(list(combinations(range(9),4))).T
rng=np.random.default_rng(159)
pairs=[(np.eye(9,dtype=int)[2],np.eye(9,dtype=int)[3]+np.eye(9,dtype=int)[6])]
pairs+=[(rng.integers(-2,3,size=9),rng.integers(-2,3,size=9)) for _ in range(10)]
pts=[(2,3,5),(3,7,-2),(-2,-3,5),(4,6,-5),(3,-5,2)][:a.samples]
sur=[]
counts={}
for sg in product(range(2),repeat=4):
    T=T0+np.einsum('i,iabc->abc',sg,S)
    for k in product(range(3),repeat=4):
        U0=C[np.arange(4),k]
        for eps in (-1,1):
            fail=False
            for xyz in pts:
                t=np.array([*xyz,eps*pow(int(np.prod(xyz))%p,-1,p)],dtype=np.int64)
                M=(T+np.einsum('i,iabc->abc',t,U0))%p
                for x,y in pairs:
                    X=np.einsum('i,ijk->jk',x,M)%p
                    Y=np.einsum('i,ijk->jk',y,M)%p
                    K0=(X@B@Y-Y@B@X)%p
                    F=(K0[I,J]*K0[K,L]-K0[I,K]*K0[J,L]+K0[I,L]*K0[J,K])%p
                    if np.any(F):fail=True;break
                if fail:break
            if not fail:
                sur.append(dict(orientation=sg,directions=k,product=eps))
                counts[str(sg)]=counts.get(str(sg),0)+1
O=dict(prime=p,point_triples=pts,contraction_pairs=[(x.tolist(),y.tolist()) for x,y in pairs],survivors=sur,counts=counts)
Path(a.out).write_text(json.dumps(O,indent=2));print('survivors',len(sur),counts)
