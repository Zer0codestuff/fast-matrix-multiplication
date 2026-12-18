"""Numerical proposal search for 7 cyclic orbits plus 2 cubes."""
from itertools import product
from pathlib import Path
import numpy as np
from random import Random
from time import perf_counter
from edge_pair_abstract import TR
HERE=Path(__file__).resolve().parent
N=13
C0=np.array([[i,j,k] for i,j,k in product(range(N),repeat=3) if (i,j,k)==min((i,j,k),(j,k,i),(k,i,j))])
IX=tuple(C0.T);E=np.eye(N);weight=np.sqrt(np.where((C0[:,0]==C0[:,1])&(C0[:,1]==C0[:,2]),1,3))

def vec(a,b,c):
    return (a[IX[0]]*b[IX[1]]*c[IX[2]]+a[IX[2]]*b[IX[0]]*c[IX[1]]+a[IX[1]]*b[IX[2]]*c[IX[0]])*weight

def tensor(U,H):
    out=sum(vec(*X) for X in U)
    for h in H:out+=h[IX[0]]*h[IX[1]]*h[IX[2]]*weight
    return out

def jac(U,H,S):
    out=[]
    for p,X in enumerate(U):
        for j in range(3):
            for i in range(N):
                if j and i==S[p][j-1]:continue
                Y=X.copy();Y[j]=E[i];out.append(vec(*Y))
    for h in H:
        for i in range(N):
            v=vec(E[i],h,h);out.append(v)
    return np.column_stack(out)

def run(R,steps):
    E0=np.array(TR,dtype=np.float64);Y=tensor(E0,[]);norm=np.linalg.norm(Y);start=perf_counter();rng=np.random.default_rng(62567);best=10.
    for s in range(R):
        drop=s%8;U=np.delete(E0,drop,axis=0);eps=[0,0.015,.08,.17,.4,.8][(s//8)%6];U+=eps*rng.normal(size=U.shape)/np.sqrt(N)
        H=rng.normal(size=(2,N))/np.sqrt(N)*(0.15+eps)
        if s//8%3==0:
            H[0]+=(E0[drop][0]+E0[drop][1]+E0[drop][2])/3
            H[1]-=(E0[drop][0]-E0[drop][1]+E0[drop][2])/3
        S=np.argmax(np.abs(U[:,1:,:]),axis=2)
        for t,X in enumerate(U):
            for j in (1,2):
                v=X[j,S[t][j-1]];X[j]/=v;X[0]*=v
        keys=[(p,j,i) for p in range(len(U)) for j in range(3) for i in range(N) if not j or i!=S[p][j-1]]
        b=tensor(U,H)-Y;v=np.linalg.norm(b);go=1e-3
        for k in range(steps):
            A=jac(U,H,S);M=A.T@A;rhs=-A.T@b;z=np.diag(M).copy();good=False
            for d in range(11):
                try:T=np.linalg.solve(M+np.diag(go*np.maximum(z,1e-12)),rhs)
                except np.linalg.LinAlgError:go*=10;continue
                W=U.copy();G=H.copy()
                for (p,j,i),t0 in zip(keys,T):W[p,j,i]+=t0
                G+=T[len(keys):].reshape(2,N)
                W0=tensor(W,G)-Y;x=np.linalg.norm(W0)
                if x<v:
                    U,H,b,v=W,G,W0,x;go=max(go/3,1e-13);good=True;break
                go*=6
            if not good or v/norm<1e-12:break
        q=v/norm
        if q<best:
            best=q;print('best',s,'drop',drop,'noise',eps,'resid',q,'iteration',k+1,'norm',max(np.linalg.norm(U,axis=2).max(),np.linalg.norm(H,axis=1).max()),'secs',round(perf_counter()-start,1),flush=True)
            np.savez(HERE/'d27-abstract-edge-cyclic23-numeric-best.npz',cycles=U,cubes=H,relative_resid=q)
        if q<1e-12:break
        if s%10==0:print('restart',s,'best',best,'resid',q,flush=True)
if __name__=='__main__':
    import sys
    run(int(sys.argv[1]),int(sys.argv[2]))
