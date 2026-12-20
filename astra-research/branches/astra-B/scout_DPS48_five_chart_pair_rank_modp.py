"""Finite-field pair-rank census of the regular five-parameter DPS grid."""
from itertools import product,combinations
from random import Random
from collections import Counter
import json,time,sys
from pathlib import Path
import numpy as np
from flint import nmod_mat
from scout_DPS48_five_chart_flip_collisions import data,evaluate,G,L,fm
def run(p,cap):
    Z=[x for x in range(p)if (64*x*x-1)%p]
    U=[data(a,p)for a in range(3)]
    A={}
    for a in range(2):
        X,E=U[a];P=np.asarray([[fm(y,p)for y in R]for R in G[a]],dtype=np.int64)
        for t in product(Z,repeat=2):
            Q=evaluate(X,E,(*t,0,0)if a==0 else (0,0,*t),p)
            D=np.zeros_like(Q)
            for r in L:D[r]=Q[r]@P.T%p
            for v in range(1,p):
                w=pow(v,-1,p) if a==0 else v
                A[a,*t,v]=(Q+(w-1)*D)%p
    V=list(product(*([Z]*4),range(1,p)))
    if cap and len(V)>cap:V=Random(702).sample(V,cap)
    T=Counter();E=[];M={};tt=time.monotonic()
    for s,t,u,w,v in V:
        z=(s,t,u,w)
        if z not in M:M[z]=evaluate(*U[2],z,p)
        J=(A[0,s,t,v],A[1,u,w,v],M[z]);R=[]
        for a,b in combinations(range(3),2):
            W=np.einsum('ri,rj->ijr',J[a],J[b],dtype=np.int64,optimize=True).reshape(256,48)%p
            R.append(nmod_mat(W.tolist(),p).rank())
        T[tuple(R)]+=1
        if min(R)<48:E.append(dict(p=z+(v,),ranks=R))
    print(p,len(V),T,time.monotonic()-tt,flush=True)
    Path(f'DPS48-FIVE-CHART-PAIR-RANK-p{p}-cap{cap}.json').write_text(json.dumps(dict(prime=p,cases=len(V),tuple_counts=[(*k,v)for k,v in T.items()],candidates=E,scope='regular finite-field parameter grid, no implied lifting to Q'),indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2])if len(sys.argv)>2 else 0)
