"""Rank4 residual C776, explicit algebraic orbit ansatz with pure slice n-P exact."""
from pathlib import Path
from itertools import product
import argparse,json,numpy as np
from scipy.optimize import least_squares
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--trials',type=int,default=10);P.add_argument('--nfev',type=int,default=230);P.add_argument('--complex',action='store_true');a=P.parse_args();rng=np.random.default_rng(777)
B=np.zeros((9,3,3));B[0,0,0]=B[0,1,1]=1;B[1,2,2]=1;B[2,0,0]=1;B[2,1,1]=-1
for j,(i,k) in enumerate([(0,1),(1,0),(0,2),(1,2),(2,0),(2,1)],3):B[j,i,k]=1
T=np.einsum('iab,jbc,kca->ijk',B,B,B);I=np.array([i for i in product(range(9),repeat=3) if i==min(i,(i[1],i[2],i[0]),(i[2],i[0],i[1]))],int);K=tuple(I.T);target=T[K]
V=[3,4,5,6,7,8];E=[5,6,7,8];L=[4,6];R=[3,8]

class C:
 def __init__(self,x):self.x=x;self.j=0
 def get(self,n):
  i=self.j;self.j+=n;return self.x[i:i+n]
 def scalar(self):return self.get(1)[0]

def arow(v,ids):
 z=np.zeros(9,dtype=v.dtype);z[ids]=v;return z

def three(part,sc):
 D=np.stack([part[0],part[1],-part[0]-part[1]])
 for i in range(3):D[:,i]+=sc[i]
 return D

def tensors(x,qchart):
 c=C(x);F=np.zeros((2,9),dtype=x.dtype)
 F[:,3:5]=c.get(4).reshape(2,2)
 for i in range(2):
  u=c.get(2);v0=c.get(2);F[:,5+2*i:7+2*i]=u[:,None]*v0
 P=three(F,[1,0,1]);cube=np.zeros(9,dtype=x.dtype);cube[0]=1;cube[2]=-1
 Q=np.zeros((2,9),dtype=x.dtype)
 for i in range(2):Q[:,5+2*i:7+2*i]=c.get(2)[:,None]*c.get(2)
 Q=three(Q,[0,1,0]);fac=[P,Q]
 A=c.get(4).reshape(2,2);delta=c.get(2);Bt=np.linalg.solve(A,-2*np.eye(2,dtype=x.dtype))/delta[:,None]
 for i in range(2):
  g=arow(c.get(6),V);g[0]=1;g[2]=1+delta[i];fac.append([arow(A[:,i],L),arow(Bt[i],R),g]);
 for i in range(3):
  ix=V if i==0 else E;A0=arow(c.get(len(ix)),ix);B0=arow(c.get(len(ix)),ix);g=arow(c.get(6),V)
  if i!=2:g[0]=g[2]=1
  if i==1:g[1]=c.scalar()
  if i==2:g[1]=1
  fac.append([A0,B0,g])
 assert c.j==len(x)
 return np.asarray(fac),cube,delta

def fun(x,qchart):
 try:
  fac,cube,delta=tensors(x,qchart)
  if not np.all(np.isfinite(fac)):raise ValueError('bad chart')
  T0=np.einsum('ia,ib,ic->abc',fac[:,0],fac[:,1],fac[:,2]);TT=T0+T0.transpose(1,2,0)+T0.transpose(2,0,1)+np.einsum('a,b,c->abc',cube,cube,cube)
  return TT[K]-target
 except (ValueError,np.linalg.LinAlgError,FloatingPointError):return np.ones(len(target),dtype=x.dtype)*(2+np.linalg.norm(x))

def rf(x):
 z=x if not a.complex else x[:len(x)//2]+1j*x[len(x)//2:];f=fun(z,0);return np.r_[f.real,f.imag] if a.complex else f

def jac(x):
 z=x if not a.complex else x[:len(x)//2]+1j*x[len(x)//2:];M=[]
 for i in range(len(z)):
  h=4e-7*max(1,abs(z[i]));zz=z.copy();zz[i]+=h;f=fun(zz,0);zz[i]-=2*h;g=fun(zz,0);M.append((f-g)/(2*h))
 M=np.array(M).T
 return np.block([[M.real,-M.imag],[M.imag,M.real]]) if a.complex else M

n=12+8+6+12+18+15+14;out=Path(a.out);J=[];best=float('inf')
for j in range(a.trials):
 x=rng.normal(size=n)*(.45 if j%2==0 else .7);x[20:24]=np.eye(2).ravel()+rng.normal(size=4)*.35;x[24:26]=-2+rng.normal(size=2)*.5
 if a.complex:x=np.r_[x,rng.normal(size=n)*.12]
 e0=float(np.linalg.norm(rf(x)));S=least_squares(rf,x,jac=jac,method='lm',max_nfev=a.nfev,ftol=1e-10,gtol=1e-10,xtol=1e-10)
 z=S.x if not a.complex else S.x[:n]+1j*S.x[n:];e=float(np.linalg.norm(rf(S.x)));Q,c,d=tensors(z,0);norm=float(np.max(np.linalg.norm(Q,axis=2).prod(axis=1)))
 if e<best:best=e;np.savez_compressed(out.with_suffix('.best.npz'),raw=z,orbits=Q,cube=c,residual=e,scale=norm,axes=B)
 J.append(dict(start=e0,finish=e,max_product_scale=norm,evals=S.nfev));out.write_text(json.dumps(J,indent=2));print(j,J[-1],flush=True)
