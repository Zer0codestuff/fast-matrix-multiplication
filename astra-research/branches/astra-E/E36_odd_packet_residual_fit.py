"""Exploratory numeric residual factorization modulo the exact nuisance space."""
from pathlib import Path
from itertools import permutations
from time import perf_counter
import json,sys
import numpy as np
import scipy.linalg as la
from scipy.optimize import least_squares
from scipy.sparse.linalg import LinearOperator
from E36_odd_edge_defect_abstract import abstract

def run(r,reps,cap):
 J={11,12,13,14,17,18,19,20};K=sorted(set(range(21))-J);n=len(K);p=Path(__file__).resolve().parent;Q=[];E=[]
 for w,*A in abstract():
    z=[(i,j) for i,a in enumerate(A) for j in J if a[j]];a=np.array(A)[:,K].astype(float);a[0]*=float(w)
    if not z:E.append(a);continue
    i,_=z[0]
    for k in range(n):
        a[i]=0;a[i,k]=1;Q.append(np.einsum('i,j,k->ijk',*a).ravel())
 U,S,_=la.svd(np.array(Q).T,full_matrices=False);q=int(sum(S>1e-8));U=np.ascontiguousarray(U[:,:q]);pr=lambda y:y-U@(U.T@y)
 E=np.stack(E,axis=-1);f=lambda D:np.einsum('ia,ja,ka->ijk',*D,optimize=True);Y=pr(f(E).ravel());den=la.norm(Y);print('nuisance dim',q,'residual norm',den,flush=True)
 def loss(x):return pr(f(x.reshape(3,n,r)).ravel())
 def err(x):return loss(x)-Y
 def jac(x):
    A,B,C=x.reshape(3,n,r)
    def mv(D):
        X,Y,Z=D.reshape(3,n,r);u=np.einsum('ia,ja,ka->ijk',X,B,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,Y,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,B,Z,optimize=True);return pr(u.ravel())
    def rmv(D):
        X=pr(D.ravel()).reshape(n,n,n)
        return np.array([np.einsum('ijk,ja,ka->ia',X,B,C,optimize=True),np.einsum('ijk,ia,ka->ja',X,A,C,optimize=True),np.einsum('ijk,ia,ja->ka',X,A,B,optimize=True)]).ravel()
    return LinearOperator((n**3,3*n*r),matvec=mv,rmatvec=rmv)
 begin=perf_counter();best=1;R=[];rng=np.random.default_rng(907101)
 for i in range(reps):
    step=i//12;L=sorted(k for k in range(12) if k!=i%12) if r==11 else sorted(rng.choice(range(12),r,replace=False));X=E[:,:,L]+(0.004*step if step<4 else 0.02)*rng.normal(size=(3,n,r))
    H=least_squares(err,X.ravel(),jac=jac,tr_solver='lsmr',max_nfev=cap,ftol=1e-12,gtol=1e-10,xtol=1e-12,tr_options={'regularize':True,'maxiter':35,'atol':1e-9,'btol':1e-9});z=la.norm(H.fun)/den;a=float(max(np.abs(H.x)));R.append(dict(rep=i,residual=z,evaluations=H.nfev,maxabs=a,optimality=H.optimality));print(R[-1],'elapsed',round(perf_counter()-begin,1),flush=True)
    if z<best:best=z;np.savez(p/f'E36-odd-universal-residual-fit-r{r}-best.npz',factors=H.x.reshape(3,n,r),residual=z)
    (p/f'E36-odd-universal-residual-fit-r{r}.json').write_text(json.dumps(dict(r=r,nuisance=q,relative_error=R),indent=2)+'\n')
    if z<1e-9:return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
