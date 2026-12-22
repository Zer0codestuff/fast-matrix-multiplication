import numpy as np
import scipy.optimize
from itertools import combinations_with_replacement
D=np.array(list(combinations_with_replacement(range(16),2)));d0,d1=D.T
M=len(D);F=np.load('scout-D828-twirl-blocks.npz');den=F['den'];mult=np.sqrt(F['mult']);Hs=[F['h'+str(i)]for i in range(392)];H0=[F['b'+str(i)].astype(float)/den*mult[h][:,None]*mult[h][None,:]for i,h in enumerate(Hs)]
S=[(h//M,h%M,G)for h,G in zip(Hs,H0)];r=np.sqrt(1+(d0!=d1));
def apply(a,b):
 sa=r*a[d0]*a[d1];sb=r*b[d0]*b[d1]
 ga=np.zeros(M);gb=ga.copy();s=0.
 for i,j,H in S:
  v=sa[i]*sb[j];d=H@v
  s+=v@d
  ga+=np.bincount(i,2*d*sb[j],minlength=M);gb+=np.bincount(j,2*d*sa[i],minlength=M)
 def back(v,g):return np.bincount(d0,r*v[d1]*g,minlength=16)+np.bincount(d1,r*v[d0]*g,minlength=16)
 return s,back(a,ga),back(b,gb)

def f(u):
 x,y=u.reshape(2,-1); p=np.linalg.norm(x);q=np.linalg.norm(y);a=x/p;b=y/q;s,da,db=apply(a,b)
 return -s,-np.r_[(da-da@a*a)/p,(db-db@b*b)/q]

rng=np.random.default_rng(42);T=[rng.normal(size=32)for _ in range(25)]+[np.ones(32)]
z=None
for s in T:
  R=scipy.optimize.minimize(f,s,jac=True,method='BFGS',options={'gtol':1e-8,'maxiter':200})
  if z is None or R.fun<z.fun:z=R; print('best',-z.fun,flush=True)
print(z.x.reshape(2,4,4)/np.linalg.norm(z.x.reshape(2,-1),axis=1)[:,None,None])
