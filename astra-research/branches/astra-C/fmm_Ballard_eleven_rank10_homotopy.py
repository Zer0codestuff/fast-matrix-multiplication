"""Constructive pilot: try genuinely shortening one surviving Ballard undecuple to 10 products."""
from pathlib import Path
from itertools import product
import argparse,json,numpy as np
from scipy.optimize import least_squares
from fmm_ballard_standard_cyclic_two_fixed import seed
H=Path('fmm_Ballard_cross_nine_CP.py').read_text();exec(H[H.index('class CP:'):H.index("J=json.loads(Path('C-FMM-307")]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--source',required=True);P.add_argument('--skip',required=True);P.add_argument('--steps',type=int,default=5);P.add_argument('--nfev',type=int,default=200);P.add_argument('--drops',type=int,default=3);P.add_argument('--noise',type=float,default=.02);P.add_argument('--only',default='*');a=P.parse_args();rng=np.random.default_rng(515)
F,U=seed();terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]]).astype(float)
J=json.loads(Path(a.source).read_text())['survivors'];excluded={tuple(v) for v in json.loads(Path(a.skip).read_text())};out={};f=Path(a.out)
for i,r in enumerate(J):
 ids=r['ids'];dims=r['result']['dims']
 if tuple(ids) in excluded or (a.only!='*' and str(i) not in a.only.split(',')):continue
 A=terms[ids];T0=np.einsum('ia,ib,ic->abc',A[:,0],A[:,1],A[:,2]);W=[np.linalg.svd(np.moveaxis(T0,j,0).reshape(9,81),full_matrices=False)[0][:,:d] for j,d in enumerate(dims)];V=[A[:,j]@W[j] for j in range(3)];T=np.einsum('ia,ib,ic->abc',*V);S=[];best=float('inf');prefs=[]
 for drop in range(len(ids)):
  J0=[i for i in range(len(ids)) if i!=drop];M=CP([v[J0] for v in V]);Z=np.einsum('i,j,k->ijk',*(v[drop] for v in V));H0=M.jac(M.start);d=np.linalg.lstsq(H0,Z.ravel(),rcond=1e-9)[0];prefs.append((float(np.linalg.norm(H0@d-Z.ravel())),drop))
 for e0,drop in sorted(prefs)[:a.drops]:
  J0=[j for j in range(len(ids)) if j!=drop];Q=[v[J0]+rng.normal(size=v[J0].shape)*a.noise for v in V];Z=np.einsum('i,j,k->ijk',*(v[drop] for v in V));hist=[]
  for s in np.linspace(0,1,a.steps+1)[1:]:
   M=CP(Q);target=T-(1-s)*Z;x=M.start
   z=least_squares(lambda x:M.fun(x,target),x,jac=M.jac,method='lm',max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12)
   Q=M.lift(z.x);e=float(np.linalg.norm(z.fun));norms=[np.linalg.norm(L,axis=1) for L in Q];g=np.prod(norms,axis=0);Q=[L*np.cbrt(g)[:,None]/w[:,None] for L,w in zip(Q,norms)]
   hist.append(dict(s=float(s),e=e,max_norm=float(g.max()),nfev=z.nfev))
  S.append(dict(drop=ids[drop],tangent=e0,history=hist));
  if e<best:
   best=e
   np.savez_compressed(f.with_name(f.stem+f'-case{i}.npz'),factors=np.stack([L@u.T for L,u in zip(Q,W)],axis=1),terms=ids,residual=e,case=i,drop=ids[drop]);
  print('case',i,'drop',ids[drop], 'residual',e,'norm',float(g.max()),flush=True)
  if e<1e-9 and float(g.max())<1e3:
   print('candidate for exact verification (not a result)',i,flush=True);break
 out[i]=dict(best=best,trials=S); f.write_text(json.dumps(out,indent=2))
