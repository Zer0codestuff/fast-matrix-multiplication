"""Non-cyclic rank-10 homotopy on the smaller Ballard T1 target."""
from pathlib import Path
import numpy as np
from sympy import Matrix
from scipy.optimize import least_squares
from fmm_ballard_standard_cyclic_two_fixed import seed
from fmm_tetrahedral_defect_complement_CP12 import CP
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--steps',type=int,default=10)
P.add_argument('--nfev',type=int,default=700);P.add_argument('--runs',type=int,default=3)
P.add_argument('--seed',type=int,default=191);P.add_argument('--drops',default='0,1,2,5,8')
a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
C,U=seed()
V=np.concatenate([np.repeat(C[:,None,:],3,axis=1)]+[np.roll(U[:3],i,axis=1) for i in range(3)])
T=np.einsum('ia,ib,ic->abc',V[:,0],V[:,1],V[:,2])
J=Matrix(T.reshape(9,81).tolist()).T.rref()[1];assert len(J)==8
W=V[:,:,list(J)].astype(float);T=T[np.ix_(J,J,J)]
assert np.array_equal(T,np.einsum('ia,ib,ic->abc',W[:,0],W[:,1],W[:,2]))
for drop in map(int,a.drops.split(',')):
  A0=W[[i for i in range(11) if i!=drop]]
  Z=np.einsum('i,j,k->ijk',*W[drop])
  for rep in range(a.runs):
    Q=A0.copy()
    if rep:Q+=rng.normal(size=Q.shape)*.035*rep
    for s in np.linspace(0,1,a.steps+1)[1:]:
        M=CP(Q);target=T-(1-s)*Z
        x=M.start;d=rng.normal(size=len(x));d/=np.linalg.norm(d);h=1e-6
        err=np.linalg.norm(M.jac(x)@d-(M.fun(x+h*d,target)-M.fun(x-h*d,target))/(2*h))
        assert err<1e-4,err
        q=least_squares(lambda x:M.fun(x,target),x,jac=M.jac,method='lm',max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
        Q=M.lift(q.x);e=float(np.linalg.norm(M.fun(q.x,target)))
        norms=np.linalg.norm(Q,axis=2);v=np.prod(norms,axis=1);Q*=np.cbrt(v)[:,None,None]/norms[:,:,None]
        row=dict(drop=drop,run=rep,step=float(s),residual=e,iterations=q.nfev,max_product_norm=float(v.max()),exact=False)
        o.append(row);print(row,flush=True)
        if s==1 and e<B:
            B=e;np.savez_compressed(F.with_suffix('.best.npz'),factors=Q,axes=J,residual=e,drop=drop)
        F.write_text(json.dumps(dict(records=o,best=(B if np.isfinite(B) else None),exact=False),indent=2))
