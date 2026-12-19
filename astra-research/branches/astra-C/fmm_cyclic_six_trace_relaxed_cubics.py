"""Constructive 6-orbit + 4-cube fit after linear elimination on a new exact Cartan seed."""
from pathlib import Path
from itertools import product,combinations_with_replacement,permutations
import argparse,json
import numpy as np
from scipy.optimize import least_squares
from fmm_cyclic_six_trace_wedge_seed import seed,tensor,verify
from fmm_ballard_c4_involution import base
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--runs',type=int,default=10)
P.add_argument('--nfev',type=int,default=800);P.add_argument('--seed',type=int,default=174)
P.add_argument('--q0',type=float,default=1);P.add_argument('--q1',type=float,default=1)
a=P.parse_args();rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
U=seed(a.q0,a.q1);E=np.zeros((9,9,9))
for i,j,k in product(range(3),repeat=3):E[3*i+j,3*j+k,3*k+i]=1
T=E-tensor(U);assert np.max(np.abs(T-T.transpose(0,2,1)))<1e-10
I=list(combinations_with_replacement(range(9),3))
i,j,k=np.array(I).T
W=np.sqrt([len(set(permutations(u))) for u in I])
Q=[W*sum(U[m,u,i]*U[m,v,j]*U[m,w,k] for u,v,w in set(permutations(K)))
  for m in range(6) for K in combinations_with_replacement(range(3),3)]
L,D,_=np.linalg.svd(np.array(Q).T,full_matrices=True);r=int((D>1e-9).sum())
P0=L[:,r:].T;V0=W*T[i,j,k];Target=P0@V0
_,R,_,_=base()
V=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
def fun(z,jac=False):
 X=z.reshape(4,9);u,v,w=X[:,i],X[:,j],X[:,k]
 if not jac:return P0@(W*(u*v*w).sum(axis=0))-Target
 J=np.zeros((len(I),4,9));p=np.arange(len(I))
 for c in range(4):
    J[p,c,i]+=v[c]*w[c];J[p,c,j]+=u[c]*w[c];J[p,c,k]+=u[c]*v[c]
 return P0@(W[:,None]*J.reshape(len(I),36))
for q in range(a.runs):
    z=(V[rng.choice(11,4,replace=False)].ravel()+rng.normal(scale=.13,size=36)) if q<5 else rng.normal(scale=.8,size=36)
    d=rng.normal(size=36);d/=np.linalg.norm(d);h=1e-6
    er=np.linalg.norm(fun(z,True)@d-(fun(z+h*d)-fun(z-h*d))/(2*h));assert er<1e-5,er
    v=least_squares(lambda x:fun(x),z,jac=lambda x:fun(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
    z=v.x;X=z.reshape(4,9);e=float(np.linalg.norm(fun(z)))
    line=dict(run=q,nfev=v.nfev,projection_rank=r,relaxed_residual=e,absmax=float(np.max(np.abs(X))),exact=False)
    o.append(line);print(line,flush=True)
    if e<B:
        B=e;c=np.linalg.lstsq(np.array(Q).T,V0-W*(X[:,i]*X[:,j]*X[:,k]).sum(axis=0),rcond=None)[0]
        np.savez_compressed(F.with_suffix('.best.npz'),z=X,cubic_corrections=c.reshape(6,10),wedge_seed=U,residual=e)
    F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
