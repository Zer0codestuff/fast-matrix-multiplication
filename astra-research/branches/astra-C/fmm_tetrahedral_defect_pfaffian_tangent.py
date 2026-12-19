"""Exact mod-prime tangent certificate for the 40D tetrahedral correction space."""
from itertools import product,combinations,combinations_with_replacement,permutations
from pathlib import Path
import numpy as np
from sympy import Matrix
import argparse,json
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--prime',type=int,default=65521)
P.add_argument('--point',default='1,1,1,1');a=P.parse_args();p=a.prime
_,R,_,_=base();V=np.array(R).reshape(23,3,9)
T0=np.einsum('ia,ib,ic->abc',V[:11,0],V[:11,1],V[:11,2])
B=np.eye(9,dtype=np.int64)[np.arange(9).reshape(3,3).T.ravel()]
U=V[11:15]
Ts=np.array([sum(np.einsum('i,j,k->ijk',*(U[m][z] for z in q)) for q in set(permutations(k)))
  for m in range(4) for k in combinations_with_replacement(range(3),3)],dtype=np.int64)
t=list(map(int,a.point.split(',')))
T=T0+sum(c*np.einsum('i,j,k->ijk',u[1],u[1],u[1]) for c,u in zip(t,U))
X=[(i,) for i in range(9)]+list(combinations(range(9),2))
F=np.array([T[list(x)].sum(axis=0) for x in X])
D=np.array([Ts[:,list(x)].sum(axis=1) for x in X])
I,J,K,L=np.array(list(combinations(range(9),4))).T
W={};rows=[];bpf=0;bad=0;records=[];tests=0
for i,j in combinations(range(len(X)),2):
    K0=(F[i]@B@F[j]-F[j]@B@F[i])%p
    pf=(K0[I,J]*K0[K,L]-K0[I,K]*K0[J,L]+K0[I,L]*K0[J,K])%p
    if np.any(pf):
        bad+=int(np.sum(pf!=0))
        if len(records)<5:records.append(dict(x=X[i],y=X[j],pf_nonzero=int(np.sum(pf!=0))))
    D0=(D[i]@B@F[j]+F[i]@B@D[j]-D[j]@B@F[i]-F[j]@B@D[i])%p
    FD=(D0[:,I,J]*K0[K,L]+K0[I,J]*D0[:,K,L]-D0[:,I,K]*K0[J,L]-K0[I,K]*D0[:,J,L]+D0[:,I,L]*K0[J,K]+K0[I,L]*D0[:,J,K])%p
    for z,col in enumerate(FD.T):
        u=col.copy()
        for k,r in W.items():u=(u-u[k]*r)%p
        jj=np.flatnonzero(u)
        if len(jj):
            k=int(jj[0]);W[k]=u*pow(int(u[k]),-1,p)%p
            rows.append(dict(x=X[i],y=X[j],pfaffian=[int(I[z]),int(J[z]),int(K[z]),int(L[z])],
                       derivative=col.tolist()))
    tests+=len(I)
O=dict(point=t,prime=p,pfaffians=tests,pfaffian_failures=bad,first_failures=records,jacobian_rank=len(W),witnesses=rows)
Path(a.out).write_text(json.dumps(O,separators=(',',':')));print({k:v for k,v in O.items() if k!='witnesses'})
