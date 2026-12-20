"""Vector rational reconstruction for each residual projective factor of F37."""
from pathlib import Path
from itertools import product
from flint import nmod_mat
import numpy as np
import json,time,sys

def idx(d):
    return [g for z in range(d+1)for g in product(range(z+1),repeat=4)if sum(g)==z]
def fit(H,p,V,G,n,d):
    ix={tuple(g):i for i,g in enumerate(H)};C=[g for g in ix if sum(g)>n]
    B=idx(d)[1:];N=len(B)
    if not B:
        if np.any(V[[ix[g]for g in C]][:,G]):return None
        return {(0,0,0,0):1}
    missing=len(H);J=np.array([[ix.get(tuple(u-v for u,v in zip(a,b,strict=True)),missing)for b in B]for a in C],dtype=np.int32)
    R0=np.array([ix[g]for g in C],dtype=np.int32)
    A=np.concatenate((V[J][:,:,G].transpose(0,2,1),(-V[R0][:,G])[:,:,None]%p),axis=2).reshape(len(C)*len(G),N+1)
    A=A[np.any(A,axis=1)]
    if not len(A):return {(0,0,0,0):1}
    R,k=nmod_mat(A.tolist(),p).rref();P=[next(j for j in range(N+1)if R[i,j])for i in range(k)]
    if N in P:return None
    F={(0,0,0,0):1}
    for i,j in enumerate(P):
        if R[i,N]:F[B[j]]=int(R[i,N])
    return F
def run(p,maxdeg):
    K=json.loads(Path(f'4x4x4_48_201_public_rank16_natural_multichart_{maxdeg}-p{p}.json').read_bytes());H=[tuple(g)for g in K['indices']];V=np.array(K['series'],dtype=np.int64)
    V=np.vstack([V,np.zeros((1,V.shape[1]),dtype=np.int64)]);I={g:i for i,g in enumerate(H)};Z=np.zeros(8,dtype=np.int64);J=[]
    modes=[(i,j)for i,j in product(range(5),repeat=2)if i+j<=maxdeg-3]
    modes.sort(key=lambda q:(sum(q),max(q),q[0]))
    tm=time.monotonic()
    for r,a in product(range(16),range(3)):
        G=list(range(24*r+8*a,24*r+8*(a+1)));U=None
        for n,d in modes:
            W=fit(H,p,V,G,n,d)
            if W is not None:
                U=dict(num_cap=n,den_cap=d,denominator=[[list(g),w]for g,w in W.items()]);break
        if U:
            X=[]
            for g in H:
                if sum(g)>U['num_cap']:continue
                Y=sum((w*V[I.get(tuple(a-b for a,b in zip(g,s,strict=True)),len(H)),G]for s,w in W.items()),Z)%p
                if np.any(Y):X.append([g,Y.tolist()])
            U['numerator']=X
        J.append(dict(slot=r,phase=a,fit=U))
        print(r,a,None if U is None else (U['num_cap'],U['den_cap'],len(U['denominator']),len(U['numerator'])),time.monotonic()-tm,flush=True)
        Path(f'DPS48-F37-VECTOR-PADE-d{maxdeg}-p{p}.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
