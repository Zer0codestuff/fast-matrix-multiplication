"""Read saturated crown9 quadratic ideal in name coordinates."""
from pathlib import Path
from itertools import combinations_with_replacement,product
from flint import nmod_mat
import numpy as np
import json,time,sys

def symprod(A,B,S,p):
    return [int((A[i]*B[j] if i==j else A[i]*B[j]+A[j]*B[i])%p)for i,j in S]
def run(p):
    data=json.loads(Path(f'B-E35-CROWN9-SATURATED-QUADRICS-p{p}.json').read_bytes());Q=data['quadrics'];n=data['N'];l=(n+1)//2
    ij=list(combinations_with_replacement(range(n),2));Z=np.eye(n,dtype=np.int64)
    A=np.vstack([Z[:l-1],Z[l-1:].sum(axis=0)-Z[:l-1].sum(axis=0)]);B=Z[l-1:]
    m=np.sum(B,axis=0)*pow(l,-1,p)%p;U=(A-m)%p;V=(B-m)%p
    T=[symprod(m,m,ij,p)]
    for X,Y in ((U,U),(U,V),(V,V)):T.append(list(map(int,np.sum([symprod(a,b,ij,p)for a,b in zip(X,Y,strict=True)],axis=0)%p)))
    X,r=nmod_mat(Q,p).nullspace();print('nullity',r)
    M=nmod_mat(T,p)*X
    K,k=M.transpose().nullspace();print('invariant intersection',k,K.tolist())
    R=[]
    for i in range(l):
        x=[int(j==i)-pow(l,-1,p)for j in range(l)]
        A=np.array([[1,int(j==i)-pow(l,-1,p),0]for j in range(l-1)]+[[1,0,int(j==i)-pow(l,-1,p)]for j in range(l)],dtype=np.int64)%p
        C=nmod_mat([symprod(A[i],A[j],list(combinations_with_replacement(range(3),2)),p) if False else [int((A[i,x]*A[j,y]+(A[i,y]*A[j,x]if x!=y else 0))%p) for x,y in combinations_with_replacement(range(3),2)]for i,j in ij],p)
        U0,rr=(nmod_mat(Q,p)*C).rref();print(i,rr,[[int(U0[j,k0])for k0 in range(6)]for j in range(rr)])
        R.append(dict(name=i,rank=rr,quadrics=[[int(U0[j,k0])for k0 in range(6)]for j in range(rr)]))
    OUT=dict(p=p,invariant_intersection=[[int(K[i,j])for i in range(4)]for j in range(k)],name_local=R)
    Path('B-E35-CROWN9-SATURATED-QUADRIC-GEOMETRY.json').write_text(json.dumps(OUT,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if len(sys.argv)>1 else 65521)
