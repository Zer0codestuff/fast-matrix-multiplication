#!/usr/bin/env python3
"""Optimize exact rank49 integer algorithm by common GL(4,Z)^3 shears."""
from pathlib import Path
import numpy as np
from random import Random
from math import exp
import itertools,json,sys,gzip
from fractions import Fraction as F
from verify_residual_rational_curve import fmmrow
D=Path(__file__).resolve().parent
def verify(S):
    A,B,C=S[:,0].reshape(len(S),16),S[:,1].reshape(len(S),16),S[:,2].reshape(len(S),16)
    T=np.einsum('ni,nj,nk->ijk',A,B,C)
    R=np.zeros((16,16,16),dtype=np.int64)
    for i,j,k in itertools.product(range(4),repeat=3):R[4*i+j,4*j+k,4*k+i]=1
    assert np.array_equal(T,R)
def move(S,m,i,j,s):
    A=S.copy()
    # Row shear on factor m, inverse column shear on the preceding factor.
    A[:,m,i,:]+=s*A[:,m,j,:]
    A[:,(m-1)%3,:,j]-=s*A[:,(m-1)%3,:,i]
    return A
def met(S):
    nz=np.count_nonzero(S);mx=int(np.max(np.abs(S)));sa=int(np.sum(np.abs(S)))
    return int(nz),mx,sa
def loss(S):
    nz,mx,sa=met(S)
    return nz+0.07*sa+ 1.5*max(0,mx-3)
def main(path,n=120000):
    D0=json.loads(path.read_text());T0=np.asarray(D0['factors'],dtype=np.int64).reshape(-1,3,4,4)
    verify(T0)
    rng=Random(882071);best=T0;Best=[];bestkey=met(T0);pop=[(T0,[])];S=T0;route=[]
    moves=[(m,i,j,s) for m in range(3) for i in range(4) for j in range(4) if j!=i for s in (-1,1)]
    E=loss(S)
    for q in range(n):
        temp=max(.25,7*(1-(q%3500)/3500)**1.8)
        if q%3500==0:
            S0,R0=rng.choice(pop);S=S0.copy();route=R0.copy();E=loss(S)
        a=rng.choice(moves);R=move(S,*a)
        if int(np.max(np.abs(R)))>12:continue
        L=loss(R)
        if L<=E or rng.random()<exp((E-L)/temp):
            S=R;E=L
            if route and route[-1]==(a[0],a[1],a[2],-a[3]):route.pop()
            else:route.append(a)
            Q=met(S)
            if Q<bestkey:
                verify(S);best=S;Best=route.copy();bestkey=Q
                pop.append((S,route.copy()))
                if len(pop)>20:pop.pop(1)
                print('new exact sparse isotope',q,Q,flush=True)
    # Strictly improve sparsity to locally optimal by one elementary shear.
    while True:
        improve=min([(met(W),a,W) for a in moves if (W:=move(best,*a)) is not None],key=lambda m:m[0])
        if improve[0]>=bestkey:break
        bestkey,a,best=improve;Best.append(a);print('improved',bestkey,flush=True)
    verify(best)
    r={'source_file':path.name,'rank':len(best),'ring':'Z','nonzeros':bestkey[0],'max_coefficient':bestkey[1],'ell1':bestkey[2],
       'factors':best.reshape(-1,3,16).tolist(),'shears':Best}
    p=D/(path.stem+'_sparse_isotope')
    p.with_suffix('.json').write_text(json.dumps(r,separators=(',',':'))+'\n')
    with gzip.open(str(p)+'_FMMQ1.txt.gz','wt') as f:
        f.write('FMMQ1 4 4 4 %s\n'%len(best))
        for t in r['factors']:f.write(fmmrow([[F(x) for x in q] for q in t],F(1))+'\n')
    print('FINAL verified integer isotope',bestkey,'shears',len(Best),flush=True)
if __name__=='__main__':main(Path(sys.argv[1]),int(sys.argv[2]) if len(sys.argv)>2 else 120000)
