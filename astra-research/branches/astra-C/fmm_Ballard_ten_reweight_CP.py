"""One free retained Ballard term: numerical pilot for full 22-term surgery, not a certificate."""
from pathlib import Path
import argparse,json,numpy as np
from scipy.optimize import least_squares
from fmm_ballard_standard_cyclic_two_fixed import seed
H=Path('fmm_Ballard_cross_nine_CP.py').read_text();exec(H[H.index('class CP:'):H.index("J=json.loads(Path('C-FMM-307")]);
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--nfev',type=int,default=300);P.add_argument('--tries',type=int,default=4);a=P.parse_args();rng=np.random.default_rng(554)
F,U=seed();terms=np.concatenate([np.repeat(F[:,None,:],3,axis=1),*[np.roll(U[:3],i,axis=1) for i in range(3)],*[np.roll(U[3:],i,axis=1) for i in range(3)]]).astype(float);i=118
J=json.loads(Path('C-FMM-414-Ballard-ten-koszul-survivors.json').read_text())['survivors'];ids=J[i]['ids'];d=J[i]['result']['dims'];A=terms[ids];T0=np.einsum('ia,ib,ic->abc',A[:,0],A[:,1],A[:,2]);W=[np.linalg.svd(np.moveaxis(T0,j,0).reshape(9,81),full_matrices=False)[0][:,:d[j]] for j in range(3)];V=[A[:,j]@W[j] for j in range(3)];T=np.einsum('ia,ib,ic->abc',*V);ff=np.einsum('i,j,k->ijk',*(terms[3,j]@W[j] for j in range(3))).ravel();p=ff/np.linalg.norm(ff)
assert all(np.linalg.norm(terms[3,j]-W[j]@(W[j].T@terms[3,j]))<1e-10 for j in range(3));
def proj(v):return v-np.outer(p,p@v) if v.ndim==2 else v-p*np.dot(p,v)
old=np.load('C-FMM-514-Ballard-ten-rank9-homotopy-case118.npz')['factors'];seeds=[(-1,[old[:,j]@W[j] for j in range(3)],None)];
for j in range(10):
 J0=[m for m in range(10) if m!=j];Q=[B[J0] for B in V];D=np.einsum('i,j,k->ijk',*(v[j] for v in V));seeds.append((j,Q,D))
best=1e100;rows=[];dest=Path(a.out)
for i,(j,Q,D) in enumerate(seeds):
 for k in range(a.tries):
  U0=[B+rng.normal(0,k*.018,B.shape) for B in Q]
  hist=[]
  for t in (np.linspace(0,1,7)[1:] if j!=-1 else [1]):
   tar=T if j==-1 else T-(1-t)*D;M=CP(U0);res=least_squares(lambda x:proj(M.fun(x,tar)),M.start,jac=lambda x:proj(M.jac(x)),method='lm',max_nfev=a.nfev,ftol=1e-12,gtol=1e-12,xtol=1e-12);U0=M.lift(res.x)
   no=[np.linalg.norm(f,axis=1) for f in U0];g=np.prod(no,axis=0);U0=[f*np.cbrt(g)[:,None]/z[:,None] for f,z in zip(U0,no)];e=float(np.linalg.norm(res.fun));delta=float(np.dot(M.fun(res.x,tar),ff)/np.dot(ff,ff));hist.append(dict(t=float(t),res=e,delta=delta,max_product_norm=float(g.max()),nfev=res.nfev));
  rows.append(dict(drop=j,try_id=k,history=hist));
  if e<best:
   best=e;np.savez_compressed(dest.with_suffix('.best.npz'),factors=np.stack([L@Q0.T for L,Q0 in zip(U0,W)],axis=1),original_ids=ids,retained_id=3,original_multiplier=1-delta,residual=e);
  print(i,j,k,e,delta,float(g.max()),flush=True);dest.write_text(json.dumps(dict(case=118,retained=3,best=best,exact=False,trials=rows),indent=2));
  if e<1e-9 and float(g.max())<1e3:print('candidate requires exact verification',flush=True);break
