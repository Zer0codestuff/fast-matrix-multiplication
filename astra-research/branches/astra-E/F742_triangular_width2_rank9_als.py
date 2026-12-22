"""Exploratory non-certificate ALS on original F730 width2 tensor, target rank9."""
import argparse, json
from itertools import product
import numpy as np
def target(t):
    T=np.zeros((4,3*t,3*t),dtype=np.complex128)
    for i in range(t):
        for a,b,o in [(0,0,0),(1,1,0),(3,2,0),(2,0,1),(3,1,1),(2,2,2)]:T[a,b*t+i,o*t+i]=1
    return T
def nseed(t,e,rng):
    G=rng.normal(size=(t,t))
    while abs(np.linalg.det(G))<.2:G=rng.normal(size=(t,t))
    Gi=np.linalg.inv(G);A=[];B=[];C=[]
    for i in range(5):
        z=np.exp(2j*np.pi*i/5)
        for k in range(t):
            A.append(np.array([e**2,e**2*z,z**2,z**3],complex));B.append(np.kron([1,z**4,z/e],G[k]));C.append(np.kron([e**-2+e*z**-4,z**-2,e*z**-3],Gi[:,k])/5)
    j=int(rng.integers(10))
    return [np.delete(np.stack(f,axis=1),j,axis=1) for f in (A,B,C)]
def rebalance(fs):
    norms=np.maximum(np.stack([np.linalg.norm(F,axis=0) for F in fs]),1e-80)
    g=np.prod(norms,axis=0)**(1/3)
    return [F*(g/norms[i])[None,:] for i,F in enumerate(fs)]
def run(T,fs,iters,rng):
    fs=rebalance(fs);r=fs[0].shape[1]
    dims=T.shape;orders=[(i,(i+1)%3,(i+2)%3) for i in range(3)]
    targets=[T.transpose(q).reshape(dims[q[0]],-1) for q in orders]
    I=np.eye(r);best=(float('inf'),None,None)
    for k in range(iters):
        for i,j,l in orders:
            U=(fs[j][:,None,:]*fs[l][None,:,:]).reshape(-1,r)
            V=U.T@U.conj()
            epsilon=max(2e-15,1e-7/(k+15))
            try:fs[i]=np.linalg.solve(V.T+epsilon*np.linalg.norm(V)*I,(targets[i]@U.conj()).T).T
            except np.linalg.LinAlgError:return best
        if k%4==0:fs=rebalance(fs)
        if k%20==0 or k==iters-1:
            fun=np.linalg.norm(T-np.einsum('ir,jr,kr->ijk',*fs))
            mag=max(np.linalg.norm(F,axis=0).max() for F in fs)
            if fun<best[0]:best=(fun,k,[F.copy()for F in fs])
            if not np.isfinite(fun) or mag>200:break
            if fun<1e-10:break
    return best
def main():
    a=argparse.ArgumentParser();a.add_argument('--trials',type=int,default=80);a.add_argument('--steps',type=int,default=12000);a.add_argument('--seed',type=int,default=742);args=a.parse_args()
    T=target(2);rng=np.random.default_rng(args.seed);best=float('inf');trajectory=[]
    for i in range(args.trials):
        r=9
        if i%4==0:fs=nseed(2,0.12+(i%7)*0.045,rng)
        else:fs=[rng.normal(size=(d,r))+rng.normal(size=(d,r))*1j*(i%2) for d in T.shape]
        err,k,fx=run(T,fs,args.steps,rng)
        trajectory.append((i,float(err),k))
        if err<best:
            best=err;print(i,err,k,float(max(np.linalg.norm(F,axis=0).max() for F in fx)),flush=True)
            np.savez('F742-triangular-width2-rank9-best.npz',A=fx[0],B=fx[1],C=fx[2],err=err,trial=i)
        if best<1e-9:break
    json.dump(dict(best=float(best),trials=trajectory),open('F742-triangular-width2-rank9.json','w'),indent=2)
if __name__=='__main__':main()
