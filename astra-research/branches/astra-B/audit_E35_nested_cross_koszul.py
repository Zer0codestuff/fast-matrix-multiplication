"""Finite Koszul certificates for the weighted crowned cross-star Q tensor."""
from itertools import product,combinations
from random import Random
from math import comb
from pathlib import Path
import json
from flint import nmod_mat
PR=65521

def coeff(l,p):
    N=2*l-bool(not p);I={a:i for i,a in enumerate(j for j in range(2*l)if p or j!=l-1)}
    A=[(i,i,i,l-1+p)for i in I]
    for i,j in product(range(l),repeat=2):
        if i==j:continue
        X=(i,i,l+j);Y=(i,l+j,l+j)
        for k in range(3):A.extend([(X[k],X[(k+1)%3],X[(k+2)%3],1),(Y[k],Y[(k+1)%3],Y[(k+2)%3],1)])
    return N,[(I[i],I[j],I[k],a)for i,j,k,a in A if i in I and j in I and k in I]
def rank(l,p,q,seed):
    N,T=coeff(l,p);z=q//2;rr=Random(seed);X=[[rr.randrange(PR)for _ in range(N)]for _ in range(q)]
    A=list(combinations(range(q),z));B=list(combinations(range(q),z+1));K={U:i for i,U in enumerate(B)}
    G=[[0]*(len(A)*N)for _ in range(len(B)*N)]
    for (i,j,k,w) in T:
        for t,V in enumerate(A):
            for a in range(q):
                if a in V:continue
                U=tuple(sorted((a,*V)));s=(-1)**U.index(a);G[K[U]*N+k][t*N+j]+=s*w*X[a][i]
    M=nmod_mat(G,PR);r=M.rank();go=comb(q-1,z)
    return dict(l=l,p=p,q=q,seed=seed,shape=(len(B)*N,len(A)*N),flat_rank=r,rank_lower=(r+go-1)//go)
def run():
    U=[]
    for l in range(3,10):
        for p in (0,1,2,5):
            for q in (5,7,9):
                if q>2*l-bool(not p):continue
                R=rank(l,p,q,767181+l*33+p*343+q*40443);U.append(R)
                print(R,flush=True)
    Path('B-E35-NESTED-CROSS-KOSZUL.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':run()
