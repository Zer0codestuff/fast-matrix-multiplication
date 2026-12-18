"""Rigorous modular rank/nullspace from sparse rows, dense seed and exact residual projection."""
from pathlib import Path
import json,sys,random
import numpy as np
from flint import nmod_mat

def dense(rows,n):
    if not rows:return np.zeros((0,n),dtype=np.int64)
    A=np.zeros((len(rows),n),dtype=np.int64)
    for i,(l,v) in enumerate(rows):A[i,l]=v
    return A
def ker(A,p):
    m,n=A.shape
    if not m:return np.eye(n,dtype=np.int64)
    B=nmod_mat(m,n,A.ravel().tolist(),p)
    D,d=B.nullspace()
    return np.array([[int(D[i,j]) for j in range(d)] for i in range(n)],dtype=np.int64).reshape(n,d)

def main(path,out):
    with open(path) as f:
        p,peeled,columns,ncomp=map(int,f.readline().split());rank=peeled;S=[];W=[]
        for z in range(ncomp):
            k,n,r=map(int,f.readline().split());assert z==k
            layout=[tuple(map(int,f.readline().split())) for _ in range(n)]
            rows=[]
            for _ in range(r):
                nnz,*A=map(int,f.readline().split());assert 2*nnz==len(A)
                rows.append((np.array(A[::2],dtype=np.int64),np.array(A[1::2],dtype=np.int64)))
            assert len(rows)==r
            step=max(n+max(32,n//3),32)
            ii=list(range(r))
            random.Random(112358+k).shuffle(ii)
            use=ii[:step];extra=ii[step:]
            K=ker(dense([rows[i] for i in use],n),p)
            before=K.shape[1]
            print('component',k,'shape',r,n,'sample nullity',before,flush=True)
            j=0
            while extra and K.shape[1]>0:
                D=[]
                for i in extra[j:j+4096]:
                    l,v=rows[i];D.append(v@K[l,:]%p)
                D=np.array(D,dtype=np.int64)
                H=ker(D,p)
                if H.shape[1]<K.shape[1]:K=K@H%p
                j+=4096
                if j>=len(extra):break
            v=K.shape[1]
            info=dict(component=k,columns=n,rows=r,rank=n-v,nullity=v)
            print(info,flush=True);S.append(info);rank+=n-v
            for j in range(v):
                w=K[:,j];w=w*pow(int(w[np.flatnonzero(w)[0]]),-1,p)%p
                W.append([(layout[i],int(a)) for i,a in enumerate(w) if a])
    obj=dict(prime=p,columns=columns,peeled=peeled,rank=rank,nullity=columns-rank,
             components=S,kernel=W)
    Path(out).write_text(json.dumps(obj,indent=2)+'\n')
    print({k:v for k,v in obj.items() if k not in ('components','kernel')},flush=True)
if __name__=='__main__':main(*sys.argv[1:])
