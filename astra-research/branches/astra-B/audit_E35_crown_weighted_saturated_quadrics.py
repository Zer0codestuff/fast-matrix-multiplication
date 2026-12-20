"""Quadratic restrictions forced by exact-saturation of the crown9 Koszul map."""
from pathlib import Path
from itertools import product,combinations,combinations_with_replacement
from random import Random
from fractions import Fraction as F
import numpy as np
from flint import nmod_mat,fmpq_mat,fmpq
import sys,time,json
from audit_E35_nested_cross_koszul import coeff
def make(l,seed,weight):
    N,T=coeff(l,weight);G=Random(seed);P=np.asarray([[G.randrange(-3,4)for _ in range(N)]for _ in range(5)],dtype=np.int64)
    A=list(combinations(range(5),2));B=list(combinations(range(5),3));J={v:i for i,v in enumerate(B)}
    E=np.zeros((5,10,10),dtype=np.int64)
    for a in range(5):
        for j,V in enumerate(A):
            if a in V:continue
            R=tuple(sorted((a,*V)));E[a,J[R],j]=(-1)**R.index(a)
    M=np.zeros((10*N,10*N),dtype=np.int64)
    for (i,j,k,w)in T:M[k::N,j::N]+=w*np.einsum('a,auv->uv',P[:,i],E)
    return M,P,E
def pull(K,P,E,n):
    S=list(combinations_with_replacement(range(n),2));W=[]
    U=np.einsum('ij,abc->ijabc',P,E) if False else np.einsum('ai,abq->ibq',P,E,optimize=True)
    for x in K:
        # x indexes 10 wedge-of-three rows, then C coordinates.
        Y=np.einsum('ibq,bj->qij',U,x.reshape((10,n)),optimize=True)
        for R in Y:
            W.append([R[i,j]if i==j else R[i,j]+R[j,i]for i,j in S])
    return np.asarray(W,dtype=np.int64)
def run(l,p,cap,weight):
    n=2*l;Q=[];O=[];tt=time.monotonic()
    for c in range(cap):
        seed=3071983+l*4681+c
        M,P,E=make(l,seed,weight);K,r=nmod_mat(M.T.tolist(),p).nullspace()
        dim=10*n-r
        
        X=np.asarray(K.tolist(),dtype=np.int64)[:,:r].T
        W=pull(X,P,E,n)%p
        Q.extend(W.tolist());R,d=nmod_mat(Q,p).rref();Q=[[int(R[i,j])for j in range(R.ncols())]for i in range(d)]
        O.append(dict(seed=seed,rank_flat=dim,quad_span=d))
        print(l,c,dim,d,time.monotonic()-tt,flush=True)
        Path(f'B-E35-CROWN{l}-WEIGHT{weight}-SATURATED-QUADRICS-p{p}.json').write_text(json.dumps(dict(record=O,quadrics=Q,N=n),separators=(',',':'))+'\n')
        if d==n*(n+1)//2:break
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 9,int(sys.argv[2])if len(sys.argv)>2 else 65521,int(sys.argv[3])if len(sys.argv)>3 else 15,int(sys.argv[4])if len(sys.argv)>4 else 1)
