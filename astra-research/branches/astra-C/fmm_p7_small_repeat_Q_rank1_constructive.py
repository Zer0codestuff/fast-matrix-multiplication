"""Complex variable-projection pilot for Q repeat binary/cube H_Q rank 1, exact slice layout."""
from pathlib import Path
from itertools import product
import argparse,json,numpy as np
from scipy.optimize import least_squares
from scipy.linalg import qr
P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--starts',type=int,default=5);P.add_argument('--nfev',type=int,default=130);P.add_argument('--triplet',action='store_true');a=P.parse_args();rng=np.random.default_rng(780)
B=np.zeros((9,3,3));B[0,0,0]=B[0,1,1]=1;B[1,2,2]=1;B[2,0,0]=1;B[2,1,1]=-1
for j,(i,k) in enumerate([(0,1),(1,0),(0,2),(1,2),(2,0),(2,1)],3):B[j,i,k]=1
T=np.einsum('iab,jbc,kca->ijk',B,B,B);D=list(range(2,9));EE=np.array([i for i in product(D,repeat=3) if i==min(i,(i[1],i[2],i[0]),(i[2],i[0],i[1]))],int);K=tuple(EE.T);bp=T[0,2:,2:];bq=T[1,2:,2:];target=T[K]

def cyc(t):
 return t+t.transpose(1,2,0)+t.transpose(2,0,1)
def P3(F):return cyc(np.einsum('i,j,k->ijk',*F))
def unpack(x):return x[:len(x)//2]+1j*x[len(x)//2:]
def real(x):return np.r_[x.real,x.imag]
def sel(A,n):return list(map(int,qr(A,pivoting=True,mode='economic')[2][:n]))

def make(z,I=None,J=None):
 # P singleton sees X_S and Y_S; Q H-rank1 occupies X_H,Y_H.
 W=np.zeros((3,9),complex);W[:2,2:5]=z[:6].reshape(2,3);W[:2,6]=z[6:8];W[:2,8]=z[8:10];W[2,:]=-W[:2].sum(axis=0);W[:,0]=1
 P0=(2/3)*P3(W);ci=10
 U=np.zeros((3,9),complex);cv=np.zeros(9,complex)
 if not a.triplet:
  gamma=(-1+1j/np.sqrt(3))/2
  U[0,7]=1;U[0,5]=-gamma-1;U[1,5]=gamma;U[2,5]=1;U[:2,1]=1;cv[1]=1;cv[5]=-1
  Q0=P3(U)+np.einsum('i,j,k->ijk',cv,cv,cv)
 else:
  g=z[ci];ci+=1;h=1-3*g
  if abs(h)<1e-8:raise ValueError('zero cube weight')
  U[:,5]=z[ci:ci+3];U[:,7]=z[ci+3:ci+6];ci+=6;cv=-g*U.sum(axis=0)/(3*h);cv[1]=1;U[:,1]=1
  Q0=g*P3(U)+h*np.einsum('i,j,k->ijk',cv,cv,cv)
 Z0=z[ci];ci+=1;Qleft=np.zeros(7,complex);Qright=np.zeros(7,complex);Qleft[6]=1;Qright[4]=1;QQ=np.outer(Qleft,Qright)
 SP=bp-P0[0,2:,2:]-Z0*QQ
 if I is None:J=sel(SP,4);I=sel(SP[:,J].T,4)
 G=z[ci:ci+16].reshape(4,4)+np.eye(4);ci+=16;assert ci==len(z)
 A0=SP[:,J];B0=np.linalg.solve(SP[np.ix_(I,J)],SP[I]);rest=SP-A0@B0;A=A0@G;B1=np.linalg.solve(G,B0);A=np.column_stack([A,Qleft]);B1=np.vstack([B1,Qright]);
 # Solve central g on D by a holomorphic normal equations variant is not required: SciPy finite differences on real params.
 C0=np.zeros((len(EE),35),complex)
 for i,(l,m,n) in enumerate(EE-2):
  for k in range(5):
   C0[i,7*k+l]+=A[m,k]*B1[k,n];C0[i,7*k+m]+=A[n,k]*B1[k,l];C0[i,7*k+n]+=A[l,k]*B1[k,m];
 Res=target-(P0+Q0)[K];g0=np.linalg.lstsq(C0,Res,rcond=1e-10)[0];out0=C0@g0-Res
 return np.r_[out0,rest.ravel(),(bq-Q0[1,2:,2:]-QQ).ravel()],dict(W=W,U=U,cv=cv,A=A,B=B1,g=g0,I=I,J=J,mu=Z0)

N=27+(7 if a.triplet else 0);out=Path(a.out);A=[];best=np.inf
for j in range(a.starts):
 z=rng.normal(size=N)*.35+1j*rng.normal(size=N)*.18
 if a.triplet:z[10]=.6+.1j
 try:r0,o=make(z)
 except (ValueError,np.linalg.LinAlgError):continue
 def fun(h):
  try:return real(make(unpack(h),o['I'],o['J'])[0])
  except (ValueError,np.linalg.LinAlgError):return np.ones(2*len(r0))*(2+np.linalg.norm(h))
 S=least_squares(fun,real(z),method='lm',max_nfev=a.nfev,ftol=1e-11,gtol=1e-11,xtol=1e-11)
 r,rp=make(unpack(S.x),o['I'],o['J']);e=float(np.linalg.norm(r));sc=float(max(np.linalg.norm(rp['g']),np.linalg.norm(rp['A']),np.linalg.norm(rp['B'])))
 if e<best:best=e;np.savez_compressed(out.with_suffix('.best.npz'),raw=unpack(S.x), residual=e,**rp)
 A.append(dict(start=float(np.linalg.norm(r0)),residual=e,scale=sc,nfev=S.nfev));print(j,A[-1],flush=True);out.write_text(json.dumps(A,indent=2))
