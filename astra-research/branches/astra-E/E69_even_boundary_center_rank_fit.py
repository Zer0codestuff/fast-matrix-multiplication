"""Numerical candidate exploration for the exact even n=34 boundary/center tensors."""
from fractions import Fraction as F
from pathlib import Path
from time import perf_counter
from scipy.linalg import svd
from scipy.optimize import least_squares
from scipy.sparse.linalg import LinearOperator
import numpy as np
import json,sys
p=Path(__file__).resolve().parent
def run(kind,reps,cap,power):
 M=json.load(open(p/'E68-even-boundary-and-center-packets-n34.json'))
 I=next(x for x in M if x['kind']==kind and (kind=='center'or x['i']==2))
 n=I['span'];G=np.array([[[float(F(z))for z in V]for V in W]for W in I['fac']]).transpose(1,2,0)
 def tensor(H):return np.einsum('ia,ja,ka->ijk',*H,optimize=True)
 T=tensor(G);U,s,_=svd(T.reshape(n,-1),full_matrices=False)
 Z=(U*(s**(-power))).transpose();L=np.einsum('ij,kja->kia',Z,G)
 # Balance each product's three gauge scales to comparable numerical column norms.
 N=np.linalg.norm(L,axis=1);L*=((N.prod(axis=0)**(1/3)/N)[:,None,:])
 Y=tensor(L);den=np.linalg.norm(Y);r=L.shape[2]-1
 def fun(D):
    A,B,C=D.reshape(3,n,r)
    return (np.einsum('ia,ja,ka->ijk',A,B,C,optimize=True).ravel()-Y.ravel())/den
 def jac(D):
    A,B,C=D.reshape(3,n,r)
    def mv(D):
       X,Y,Z=D.reshape(3,n,r)
       return (np.einsum('ia,ja,ka->ijk',X,B,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,Y,C,optimize=True)+np.einsum('ia,ja,ka->ijk',A,B,Z,optimize=True)).ravel()/den
    def rmv(D):
       X=D.reshape(n,n,n)
       return np.array([np.einsum('ijk,ja,ka->ia',X,B,C,optimize=True),np.einsum('ijk,ia,ka->ja',X,A,C,optimize=True),np.einsum('ijk,ia,ja->ka',X,A,B,optimize=True)]).ravel()/den
    return LinearOperator((n**3,3*n*r),matvec=mv,rmatvec=rmv)
 t0=perf_counter();g=np.random.default_rng(907101);W=[];best=1
 for i in range(reps):
    C=np.delete(L,i%(r+1),axis=2)
    if i>=r+1:C+=g.normal(0,.01+(i-r-1)*.008,C.shape)
    Q=least_squares(fun,C.ravel(),jac=jac,tr_solver='lsmr',max_nfev=cap,ftol=1e-12,gtol=1e-12,xtol=1e-12,tr_options={'regularize':True,'maxiter':45,'atol':1e-10,'btol':1e-10})
    rel=np.linalg.norm(Q.fun);n0=dict(rep=i,relative=float(rel),evaluations=Q.nfev,elapsed=perf_counter()-t0);W.append(n0)
    if rel<best:
       best=rel;np.savez(p/f'E69-even-{kind}-rank{r}-fit-best.npz',factors=Q.x.reshape(3,n,r),relative=rel,coordinate_change=Z)
       print('best',n0,flush=True)
    (p/f'E69-even-{kind}-rank{r}-fit-reps.json').write_text(json.dumps(W,indent=2)+'\n')
    if rel<1e-10:print('floating candidate only',flush=True);return
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),float(sys.argv[4]))
