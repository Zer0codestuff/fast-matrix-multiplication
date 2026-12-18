"""Numerical proposal generator, not a rank certificate."""
from collections import defaultdict
from pathlib import Path
import gzip,json,sys
from time import perf_counter
import numpy as np
from merge_weighted_pairs_exact import load,read
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def factor_data(Q):
    out=[]
    for j in range(3):
        F=[dict(V[j]) for w,V in Q];D=sorted({i for g in F for i in g})
        U=[[g.get(i,0) for g in F] for i in D];B,_=exact_rows(U)
        A=np.array(B,dtype=np.float64);S=np.linalg.svd(A,full_matrices=False)
        out.append(S[2])
    out[0]*=np.array([float(w) for w,V in Q])
    return out

def cp_tensor(A):
    return np.einsum('ir,jr,kr->ijk',*A,optimize=True)

def proposal(T,A,steps):
    R=A[0].shape[1];tensors=[T.transpose(i,(i+1)%3,(i+2)%3).reshape(T.shape[i],-1) for i in range(3)]
    H0=0.;best=1.;out=None
    for z in range(steps):
        for i in range(3):
            k,l=(i+1)%3,(i+2)%3
            U,V=A[k],A[l];Q=(U.T@U)*(V.T@V)
            W=(U[:,None,:]*V[None,:,:]).reshape(-1,R)
            X=tensors[i]@W
            try:A[i]=np.linalg.solve(Q+np.eye(R)*(1e-13*np.trace(Q)/R),X.T).T
            except np.linalg.LinAlgError:A[i]=X@np.linalg.pinv(Q)
            # Balance gauges without changing the product.
            B=np.stack([np.maximum(np.linalg.norm(Y,axis=0),1e-40) for Y in A]);m=np.exp(np.log(B).mean(axis=0))
            A=[Y*(m/x)[None,:] for Y,x in zip(A,B)]
        if z%10==0 or z+1==steps:
            err=np.linalg.norm(T-cp_tensor(A))/np.linalg.norm(T)
            if err<best:best=err;out=[Y.copy() for Y in A]
            if err<1e-10:break
            if z>=200 and abs(H0-best)<1e-9:break
            H0=best
    return best,out,z+1

def run(rep,steps):
    pref='49x54x53_m60246_Q_global_marked_drop'
    c,=[q for q in json.load(open(HERE/(pref+'-koszul-packet-rank-obstructions.json'))) if len(q['ids'])==24];I=set(c['ids'])
    with gzip.open(HERE/(pref+'.txt.gz'),'rt') as s:load(s);G={i:read(L) for i,L in enumerate(s) if i in I}
    F=factor_data([G[i] for i in c['ids']]);T=cp_tensor(F)
    assert T.shape==(12,19,10);rng=np.random.default_rng(116625);best=1.;before=perf_counter()
    for i in range(rep):
        drop=i%24;eps=[0,0.005,0.03,0.12,0.3][(i//24)%5]
        A=[np.delete(Y,drop,axis=1) for Y in F]
        for Y in A:Y+=eps*np.linalg.norm(Y,axis=0)*rng.normal(size=Y.shape)/np.sqrt(Y.shape[0])
        b,D,z=proposal(T,A,steps)
        if b<best:
            best=b
            np.savez(HERE/'d27-fixed-packet24-als-best.npz',tensor=T,a=D[0],b=D[1],c=D[2],relative_residual=b)
            print('best',i,'drop',drop,'noise',eps,'resid',b,'iterations',z,'time',round(perf_counter()-before,1),flush=True)
        if b<1e-10:break
        print('run',i,'drop',drop,'noise',eps,'resid',b,'iterations',z,'time',round(perf_counter()-before,1),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]))
