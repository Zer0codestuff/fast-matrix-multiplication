"""Exploratory fit only, for the unconstrained 7³ residual."""
from pathlib import Path
from itertools import product
from time import perf_counter
import json,sys
import numpy as np
from scipy.optimize import least_squares
from scipy.sparse.linalg import LinearOperator
from E36_odd_edge_defect_abstract import abstract
p=Path(__file__).resolve().parent
def run(reps,cap):
  J=(1,4,6,7,8,9,10);X=np.zeros((21,7))
  for j,k in enumerate(J):X[k,j]=1
  X[2,0]=X[5,1]=-1
  L=np.array([[np.array(v)@X for v in U]for w,*U in abstract()if all(np.any(np.array(v)@X)for v in U)]).transpose(1,2,0)
  assert L.shape==(3,7,12)
  N=7;r=11
  Y=np.einsum('ia,ja,ka->ijk',*L,optimize=True)
  den=np.linalg.norm(Y);Y=Y.ravel()
  def fun(D):
    A,B,C=D.reshape(3,N,r);return (np.einsum('ia,ja,ka->ijk',A,B,C,optimize=True).ravel()-Y)/den
  def jac(D):
    A,B,C=D.reshape(3,N,r)
    def mv(D):
       X,Y,Z=D.reshape(3,N,r)
       return (np.einsum('ia,ja,ka->ijk',X,B,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,Y,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,B,Z,optimize=True)).ravel()/den
    def rmv(D):
       X=D.reshape(N,N,N)
       return np.array([np.einsum('ijk,ja,ka->ia',X,B,C,optimize=True),np.einsum('ijk,ia,ka->ja',X,A,C,optimize=True),np.einsum('ijk,ia,ja->ka',X,A,B,optimize=True)]).ravel()/den
    return LinearOperator((N**3,3*N*r),matvec=mv,rmatvec=rmv)
  t0=perf_counter();g=np.random.default_rng(907101);W=[];best=1
  for i in range(reps):
    C=np.delete(L,i%12,axis=2)
    if i>=24:C+=g.normal(0,.05+(i-24)*.008,C.shape)
    Q=least_squares(fun,C.ravel(),jac=jac,tr_solver='lsmr',max_nfev=cap,ftol=1e-12,gtol=1e-12,xtol=1e-12,tr_options={'regularize':True,'maxiter':45,'atol':1e-10,'btol':1e-10})
    rel=np.linalg.norm(Q.fun);n=dict(rep=i,relative=rel,evaluations=Q.nfev,elapsed=perf_counter()-t0);W.append(n)
    if rel<best:
       best=rel;np.savez(p/'E65-E36-unconstrained-fit-best.npz',factors=Q.x.reshape(3,N,r),relative=rel)
       print('best',n,flush=True)
    (p/'E65-E36-unconstrained-fit-reps.json').write_text(json.dumps(W,indent=2)+'\n')
    if rel<1e-10:print('floating candidate only',flush=True);return
if __name__=='__main__':run(*map(int,sys.argv[1:]))
