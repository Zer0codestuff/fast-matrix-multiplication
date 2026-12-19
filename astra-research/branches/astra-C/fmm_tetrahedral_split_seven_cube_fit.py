"""Fit the projected exact affine seven-cube condition, with real or complex factors."""
from itertools import product,combinations,combinations_with_replacement
from pathlib import Path
import numpy as np
from sympy import sympify,Poly,QQ
from scipy.optimize import least_squares
from fmm_ballard_c4_involution import base
import argparse,json
P=argparse.ArgumentParser()
P.add_argument('--out',required=True);P.add_argument('--chart',type=int,default=0)
P.add_argument('--complex',action='store_true');P.add_argument('--runs',type=int,default=12)
P.add_argument('--nfev',type=int,default=1000);P.add_argument('--seed',type=int,default=164);a=P.parse_args()
q=json.loads(Path('C-FMM-162-seven-cube-affine-charts.json').read_text())[str(a.chart)]
S=np.array([[[sympify(z) for z in row] for row in r] for r in q['slices']],dtype=object)
H=tuple(map(sympify,q['parameters']))
I=np.array(list(combinations_with_replacement(range(7),3)));i,j,k=I.T
Wt=np.sqrt([1 if x==z else (3 if x==y or y==z else 6) for x,y,z in I])
C=[];Q=[]
for x,y,z in I:
 f=Poly(S[x,y,z],*H,domain=QQ)
 C.append(float(f.coeff_monomial((0,)*len(H))))
 Q.append([float(f.coeff_monomial(v)) for v in np.eye(len(H),dtype=int).tolist()])
C=np.array(C)*Wt;Q=np.array(Q)*Wt[:,None]
U,D,V=np.linalg.svd(Q,full_matrices=True);r=int(np.sum(D>1e-9))
W=U[:,r:].T;C0=W@C;assert r==18,r
L=np.array([[float(sympify(z)) for z in row] for row in q['left']])
_,R,_,_=base();v=np.array([(-q[1] if i==0 else q[0]).ravel() for i,q in enumerate(R[:11])],dtype=float)
w=v@L.T
rng=np.random.default_rng(a.seed);F=Path(a.out);o=[];B=float('inf')
def field(z):
 return z.reshape(7,7) if not a.complex else (z[:49]+1j*z[49:]).reshape(7,7)
def packed(z):
 return z.ravel() if not a.complex else np.r_[z.ravel().real,z.ravel().imag]
def fun(z,jac=False):
 X=field(z);u,v,w=X[:,i],X[:,j],X[:,k]
 if not jac:return packed(W@((u*v*w).sum(axis=0)*Wt)-C0)
 J=np.zeros((len(I),7,7),dtype=X.dtype)
 p=np.arange(len(I))
 for c in range(7):
    J[p,c,i]+=v[c]*w[c]
    J[p,c,j]+=u[c]*w[c]
    J[p,c,k]+=u[c]*v[c]
 D=W@(J.reshape(len(I),49)*Wt[:,None])
 return D if not a.complex else np.block([[D.real,-D.imag],[D.imag,D.real]])
seeds=sorted((np.linalg.norm(fun(packed(w[list(S)]))),S) for S in combinations(range(11),7))
for r in range(a.runs):
 X=w[list(seeds[r%len(seeds)][1])].copy()
 if r:X+=rng.normal(scale=.04*r,size=X.shape)
 if a.complex:X=X+1j*rng.normal(scale=.15+.03*r,size=X.shape)
 z=packed(X);h=1e-7;d=rng.normal(size=len(z));d/=np.linalg.norm(d)
 er=np.linalg.norm(fun(z,True)@d-(fun(z+h*d)-fun(z-h*d))/(2*h));assert er<1e-5,er
 v=least_squares(lambda x:fun(x),z,jac=lambda x:fun(x,True),max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
 X=field(v.x);e=float(np.linalg.norm(fun(v.x)))
 target=(X[:,i]*X[:,j]*X[:,k]).sum(axis=0)*Wt
 u=np.linalg.lstsq(Q,target-C,rcond=None)[0]
 line=dict(run=r,residual=e,nfev=v.nfev,max_factor=float(np.max(np.abs(X))),max_affine_coordinate=float(np.max(np.abs(u))),exact=False)
 o.append(line);print(line,flush=True)
 if e<B:
    B=e;np.savez_compressed(F.with_suffix('.best.npz'),z=X,affine=u,parameters=list(map(str,H)),residual=e)
 F.write_text(json.dumps(dict(records=o,best=B,exact=False),indent=2))
