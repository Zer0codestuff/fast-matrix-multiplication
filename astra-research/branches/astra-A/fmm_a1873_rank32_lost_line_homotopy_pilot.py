"""Bounded constructive search for a mixed 32-product lift of a certified 29 core.
Numerical outputs are candidates only; source tensor is a physical 33-slot subtotal."""
import os
for a in ('OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
 os.environ[a]='1'
import numpy as np,scipy.linalg as la,scipy.optimize as so
import time, itertools as it,json
from fractions import Fraction
from fmm_a1857_lost_ray_quotient_saturation import frame,targets

def get(S,J,c,block):
 V=next(Z for Z in json.load(open('FMM-A1868-remaining-lost-line-constructive-slices-result.json'))if Z['E']==J and Z['cut']==c)
 H=json.load(open('FMM-A1724-six-parameter-shared-contact-family-result.json'))['hits']
 grp=[[i for j in (d,d+3)for i in H[j]]for d in range(3)]
 U=[[{i:Fraction(v)for i,v in F}for F in T]for T in V['terms']]
 old=[S[i]for J0 in grp if J0!=grp[block]for i in J0]
 orig=[S[i]for J0 in grp for i in J0]+[S[i]for i in J]
 seed=old+U+[S[i]for i in J]
 assert len(orig)==33 and len(seed)==32
 order=[(c+1)%3,(c+2)%3,c]
 def d0(K,d):return np.array([[float(T[d].get(i,0))for T in K]for i in range(36)])
 X=[];Y=[];pack=[]
 for k,h in enumerate(order):
  org,new=d0(orig,h),d0(seed,h)
  if k==2:
   Z,Q=la.qr(org[:,-3:],mode='economic');assert np.linalg.matrix_rank(Q)==3
   D=la.orth(org-Z@(Z.T@org));Q=np.concatenate([D,Z],axis=1)
  else:Q=la.orth(org)
  U0=Q.T@org;U1=Q.T@new
  assert np.max(np.abs(org-Q@U0))<1e-10 and np.max(np.abs(new-Q@U1))<1e-10
  X.append(U0);Y.append(U1);pack.append(Q)
 return X,Y,pack

def tensor(F):return np.einsum('ir,jr,kr->ijk',*F,optimize=True)
def forward(A,B,T):
 d=(A[:,None,:]*B[None,:,:]).reshape(-1,A.shape[1])
 C,_,_,_=la.lstsq(d,T,cond=1e-12,lapack_driver='gelsy')
 R=d@C-T
 return d,C,R

def fit(T,A,B,steps=400):
 n,m,k=T.shape;r=A.shape[-1]
 T=T.reshape(n*m,k)
 x=np.vstack([A,B]).ravel()
 def f(x):
  Z=x.reshape(n+m,r);A=Z[:n];B=Z[n:]
  d,C,R=forward(A,B,T)
  loss=np.sum(R*R)
  G=(2*R@C.T).reshape(n,m,r)
  ga=np.einsum('ijr,jr->ir',G,B,optimize=True)
  gb=np.einsum('ijr,ir->jr',G,A,optimize=True)
  return loss,np.vstack([ga,gb]).ravel()
 v=so.minimize(f,x,jac=True,method='L-BFGS-B',options={'maxiter':steps,'gtol':1e-12,'ftol':1e-15,'maxcor':20,'maxls':25})
 Z=v.x.reshape(n+m,r);A=Z[:n];B=Z[n:];d,C,R=forward(A,B,T)
 C=C.T
 norm=np.linalg.norm(T);rel=np.linalg.norm(R)/norm
 mx=max(np.linalg.norm(d,axis=0)*np.linalg.norm(C,axis=0))/norm
 return A,B,C,float(rel),float(mx),int(v.nit)

def main():
 S,I,_,_=frame();rng=np.random.default_rng(1873);O=[];B=[]
 plans=[(109,1),(112,1),(135,1),(136,2),(148,2),(149,2)]
 deadline=time.monotonic()+210
 for first,h in plans:
  for J,t,k,g,w,K,W,d in targets():
   if J[0]!=first or t['c']!=h:continue
   if h==1 and first==135 and J!=[135,136,138]:continue
   if h==2 and first==148 and J!=[148,149,151]:continue
   if time.monotonic()>deadline:break
   X,Y,pack=get(S,J,h,k);A,B0,C=Y
   normA=np.linalg.norm(A,axis=0);normB=np.linalg.norm(B0,axis=0)
   A=A/normA;B0=B0/normB
   LOG=[]
   for trial in range(4):
    a0=A.copy();b0=B0.copy()
    if trial:
     scale=(.005,.03,.10)[trial-1]
     a0+=rng.normal(size=a0.shape)*scale;b0+=rng.normal(size=b0.shape)*scale
    out=[]
    for e in (.04,.15,.4,1.0):
     if time.monotonic()>deadline:break
     C0=X[2].copy();C0[-3:]*=e;T0=tensor([X[0],X[1],C0])
     a0,b0,c0,rel,rho,step=fit(T0,a0,b0,250 if e<1 else 650)
     out.append([e,rel,rho,step]);print(J,h,trial,e,rel,'maxatom',rho,flush=True)
     if e==1:
      B.append([rel,J,h,trial,a0.tolist(),b0.tolist(),c0.tolist(),[U.tolist()for U in pack]])
     if e==1 and rel<1e-10:break
    LOG.append(out)
   O.append(dict(E=J,axis=h,rows=LOG))
 with open('FMM-A1873-rank32-lost-line-homotopy-pilot-result.json','x')as file:json.dump(dict(runs=O,best=sorted(B,key=lambda q:q[0])[:3],time_limit_seconds=210),file,indent=2)
if __name__=='__main__':main()
