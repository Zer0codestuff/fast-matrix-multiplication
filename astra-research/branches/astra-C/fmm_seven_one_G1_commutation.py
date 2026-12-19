"""Commuting pencil search in the 23-dimensional affine linear relaxation C247."""
import sys,argparse,math,json
from pathlib import Path
from itertools import combinations
import numpy as np
from scipy.linalg import expm,qr
from scipy.optimize import least_squares
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--samples',type=int,default=10)
P.add_argument('--nfev',type=int,default=150);P.add_argument('--per-gauge',type=int,default=4)
P.add_argument('--seed',type=int,default=283)
a=P.parse_args()
sys.argv=[__file__,'--out',a.out]
from fmm_seven_one_G1_linear_relaxation import fit,excep
rng=np.random.default_rng(a.seed)
ii,jj=np.asarray(list(combinations(range(7),2))).T
def prep(G2):
 M,R,E=excep(G2);_,_,J=qr(M,pivoting=True);J=J[:4];_,_,I=qr(M[:,J].T,pivoting=True);I=I[:4]
 H,R,Y,r=fit(G2,I,J,raw=True)
 assert np.linalg.norm(H@Y-R)<1e-6
 U,s,V=np.linalg.svd(H,full_matrices=False)
 Z=V[r:,:].T
 A0=Y.reshape(18,7)[:16,:].reshape(4,4,7).transpose(2,0,1)
 B0=Z.reshape(18,7,-1)[:16,:,:].reshape(4,4,7,-1).transpose(3,2,0,1)
 return Z,Y,A0,B0,np.asarray(I),np.asarray(J)
def fun(y,A,B):
 L=A+np.einsum('t,tijk->ijk',y,B)
 return (L[ii]@L[jj]-L[jj]@L[ii]).ravel()
def jac(y,A,B):
 L=A+np.einsum('t,tijk->ijk',y,B)
 J=B[:,ii]@L[jj]+L[ii]@B[:,jj]-B[:,jj]@L[ii]-L[jj]@B[:,ii]
 return J.reshape(len(B),-1).T
O=[];F=Path(a.out);best=np.inf
for g in range(a.samples):
 G2=np.eye(2) if g==0 else expm(rng.normal(0,.35,(2,2)))@np.diag([1.,(-1.)**g])
 try:Z,Y,A,B,I,J=prep(G2)
 except (ValueError,np.linalg.LinAlgError,AssertionError) as e:
    print('skip gauge',g,str(e),flush=True);continue
 for j in range(a.per_gauge):
    x=np.zeros(len(B)) if j==0 else rng.normal(0,.4,len(B))
    try:
        ans=least_squares(lambda y:fun(y,A,B),x,jac=lambda y:jac(y,A,B),max_nfev=a.nfev,
                          xtol=2e-11,ftol=2e-11,gtol=2e-11)
        cost=float(np.linalg.norm(ans.fun))
        p=(A+np.einsum('t,tijk->ijk',ans.x,B))
        cond=[]
        for i in range(5):
            K=np.einsum('x,xij->ij',rng.normal(size=7),p)
            eig,X=np.linalg.eig(K)
            cond.append(float(np.linalg.cond(X)))
        q=dict(gauge=g,trial=j,commutator_residual=cost,best_eigenvector_condition=min(cond),
               affine_dimension=len(B),iters=int(ans.nfev),max_param=float(np.max(np.abs(ans.x))))
        if cost<best:
            best=cost;np.savez_compressed(F.with_suffix('.best.npz'),coeffs=Y+Z@ans.x,
                         pencil=p,G2=G2,I=I,J=J,commutator=cost)
    except (ValueError,np.linalg.LinAlgError) as e:
        q=dict(gauge=g,trial=j,error=str(e))
    O.append(q);print(q,flush=True)
    F.write_text(json.dumps(dict(records=O,best=best if np.isfinite(best) else None,exact=False),indent=2))
    if best<1e-9 and q.get('best_eigenvector_condition',1e10)<1e6:sys.exit(0)
