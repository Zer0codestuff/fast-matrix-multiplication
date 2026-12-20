"""Polynomial deletion constraints for the unweighted l6 crown.
Each row is a times (or b times) the transverse projection coordinate times
a Schur rank-two minor, hence required for a rank18 symmetric summand in
one fixed two-exception chart.  No finite-field SAT-to-Q inference is used:
only linear ranks of coefficient rows lifted by their rational formulas.
"""
from functools import lru_cache
from itertools import combinations,product
from pathlib import Path
import json,time,sys
import numpy as np
from flint import nmod_mat
from audit_E35_crown_weight9_duplicate_uniform_rank import build

@lru_cache(None)
def mon(d,n=5):
    if n==1:return ((d,),)
    return tuple((i,*t)for i in range(d+1)for t in mon(d-i,n-1))
@lru_cache(None)
def dest(a,b):
    D={v:i for i,v in enumerate(mon(a+b))}
    return np.array([D[tuple(x+y for x,y in zip(u,v))]for u in mon(a)for v in mon(b)],dtype=np.int64)
def mul(A,B,a,b,p):
    Y0=np.zeros(len(mon(a+b)),dtype=np.int64)
    np.add.at(Y0,dest(a,b),np.multiply.outer(A,B).ravel())
    return Y0%p

P=65521;L=6;N=2*L
U=list(combinations(range(5),2));V=list(combinations(range(5),3))
sign=lambda T:(-1)**sum(x>y for i,x in enumerate(T)for y in T[i+1:])
C=[]
for e in U:
    f=tuple(u for u in range(5)if u not in e)
    C.extend((V.index(f)*N+i,sign(e+f))for i in range(N))

def rcols(M,p):
    A,r=nmod_mat(M.tolist(),p).rref()
    return [next(i for i in range(M.shape[1])if A[j,i])for j in range(r)]

def zchart(swap=False,p=P):
    # variables a,b,c,d,q ; a/b first exception, c/d second, q common A baseline.
    a,b,c,d,q=np.asarray([[int(x==j)for x in range(5)]for j in range(5)],dtype=np.int64)
    t=(q+pow(6,-1,p)*(a+c-b-d))%p
    if swap:a,b,c,d=c,d,a,b
    return np.stack((q+a,q,q+c,q,q,q,t+b,t,t+d,t,t,t))%p, (a,b)

def matrices(seed,sw,p):
    G,H,X=build(6,seed)
    F=np.array([[a*x for x in G[j]]for j,a in C],dtype=np.int64)%p
    cols=rcols(F,p)
    if len(cols)!=101:return None
    M=np.asarray(nmod_mat(F[np.ix_(cols,cols)].tolist(),p).inv().tolist(),dtype=np.int64)
    Z,B0=zchart(sw,p);X=np.asarray(X,dtype=np.int64)
    ZA=Z[:,::-1] # mon(1) ordering reversed relative to the named variables
    W=X@ZA%p; A=X[:,:L].sum(axis=1)%p;B=X[:,L:].sum(axis=1)%p
    H=np.stack((X[:,0]-pow(L,-1,p)*A,X[:,L]+pow(L,-1,p)*A,A+B))%p
    if nmod_mat(H.tolist(),p).rank()!=3:return
    f0=np.stack((X[:,0],X[:,L],A,B)).tolist()
    HH,n0=nmod_mat(f0,p).nullspace()
    if n0!=1:return
    h=(np.array([HH[i,0]for i in range(5)],dtype=np.int64)@W)%p
    E=[]
    for e,f in combinations(H,2):
        X0=[]
        for i,j,k in V:
            X0.append(((e[j]*f[k]-e[k]*f[j])*W[i]+(e[k]*f[i]-e[i]*f[k])*W[j]+(e[i]*f[j]-e[j]*f[i])*W[k])%p)
        E.append(np.asarray([a*mul(X0[j//N],ZA[j%N],1,1,p)%p for i in cols for j,a in [C[i]]],dtype=np.int64))
    S={}
    for i in range(3):
        A0=E[i].T@M%p
        for j in range(i,3):
            X0=A0@E[j]%p;Y0=np.zeros(len(mon(4)),dtype=np.int64)
            np.add.at(Y0,dest(2,2),X0.ravel());S[i,j]=S[j,i]=Y0%p
    R=[]
    for a,b in combinations(range(3),2):
        for c,d in combinations(range(3),2):
            if (a,b)>(c,d):continue
            u=(mul(S[a,c],S[b,d],4,4,p)-mul(S[a,d],S[b,c],4,4,p))%p
            v=mul(u,h,8,1,p)
            for w in B0:R.append(mul(v,w[::-1],9,1,p))
    return np.asarray(R,dtype=np.int64)

def run(cap,p):
    I=[i for i,(a,b,c,d,q) in enumerate(mon(10))if a+b>0 and c+d>0]
    D=sorted(set(range(len(mon(10))))-set(I));K=[];N=[]
    for seed in range(129085,129085+cap):
        for sw in (False,True):
            Y=matrices(seed,sw,p)
            if Y is None:continue
            assert not np.any(Y[:,D]), (seed,sw)
            K.append(Y[:,I]);N.append([seed,sw])
        if len(K)>=32 or seed==129084+cap:
            A=np.vstack(K)
            R,r=nmod_mat(A.tolist(),p).rref()
            print(seed,len(N),r,len(I),flush=True)
            K=[np.asarray(R.tolist()[:r],dtype=np.int64)]
            if r==len(I):break
    W=np.asarray(R.tolist()[:r],dtype=np.int64)
    piv=[];std=[]
    for i,F in enumerate(W):
        j=int(np.flatnonzero(F)[0]);piv.append(j)
        if np.count_nonzero(F)==1:std.append(j)
    q0=[mon(10)[i]for j,i in enumerate(I)if j not in piv]
    q1=[mon(10)[i]for j,i in enumerate(I)if j not in std]
    print('nonpivots',q0,flush=True)
    print('not monomial',len(q1),q1[:50],flush=True)
    J=dict(prime=p,rank=r,dimension=len(I),seeds=N,degree=10,complete=r==len(I),nonpivots=q0,nonmonomials=q1)
    Path(f'B-E35-CROWN6-TWO-EXCEPTION-DELETION-v1-cap{cap}-p{p}.json').write_text(json.dumps(J)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 120,int(sys.argv[2])if len(sys.argv)>2 else P)
