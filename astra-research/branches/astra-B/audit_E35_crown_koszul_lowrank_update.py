"""Block+aggregate low-rank representation of unweighted crown Koszul q5 form."""
from pathlib import Path
from itertools import combinations
from random import Random
from flint import nmod_mat
import numpy as np
import sys,time,json
p=65521
def sig(g):return (-1)**sum(a>b for i,a in enumerate(g)for b in g[i+1:])
def base():
    A=list(combinations(range(5),2));J={v:i for i,v in enumerate(A)};E=np.zeros((5,10,10),dtype=np.int64)
    for a in range(5):
        for i,k in enumerate(A):
            if a in k:continue
            u=tuple(i0 for i0 in range(5)if i0!=a and i0 not in k)
            E[a,J[u],i]=sig((a,*k,*u))
    return E
def run():
    R=[];tt=time.monotonic();E=base();L=lambda v:np.einsum('i,ijk->jk',v,E,optimize=True)%p
    for l in range(5,19):
        G=Random(28481+l*414);A=np.array([[G.randrange(p)for _ in range(5)]for _ in range(l)],dtype=np.int64);B=np.array([[G.randrange(p)for _ in range(5)]for _ in range(l)],dtype=np.int64)
        abar=A.sum(axis=0)%p;bbar=B.sum(axis=0)%p;K=[];F=[];c=[]
        J=np.eye(10,dtype=np.int64);Z=np.zeros_like(J)
        D=np.block([[Z,Z,Z,J],[Z,Z,J,Z],[Z,J,Z,Z],[J,Z,Z,Z]])
        for i in range(l):
            X,Y=A[i],B[i]
            M=np.block([[L((l-1)*X+bbar-Y),-L(X+Y)],[-L(X+Y),L((l-1)*Y+abar-X)]])%p
            U=np.block([[J,L(X),Z,Z],[Z,Z,J,L(Y)]])%p
            f,k=nmod_mat(M.tolist(),p).nullspace();F.append((np.asarray(f.tolist(),dtype=np.int64)[:,:k].T@U%p).tolist());c.append(k);K.append((M,U))
        S=nmod_mat([Q for P in F for Q in P],p).rank()
        U=np.vstack([q for M,q in K]);T=np.zeros((20*l,20*l),dtype=np.int64)
        for i,(M,V) in enumerate(K):T[20*i:20*(i+1),20*i:20*(i+1)]=M
        T=(T+U@D@U.T)%p;r=nmod_mat(T.tolist(),p).rank()
        d=dict(l=l,local_nullities=c,restriction_rank=S,whole_rank=r,update_guarantee=20*l-sum(c)+2*S-40)
        R.append(d);print(d,time.monotonic()-tt,flush=True)
    Path('B-E35-CROWN-LOWRANK-UPDATE-SCOUT.json').write_text(json.dumps(R,indent=2)+'\n')
if __name__=='__main__':run()
