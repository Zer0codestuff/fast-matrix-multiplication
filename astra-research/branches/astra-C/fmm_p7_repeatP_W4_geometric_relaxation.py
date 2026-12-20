"""Numerical attempt at p7+1, repeated P, zero central defect/W=4. No numerical claim is a formula."""
from pathlib import Path
from itertools import product
import argparse,json,numpy as np
from scipy.linalg import sqrtm
from scipy.optimize import least_squares
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--samples',type=int,default=5);p.add_argument('--opt',type=int,default=12);p.add_argument('--nfev',type=int,default=65);p.add_argument('--profile',default='all');a=p.parse_args();rng=np.random.default_rng(581)
w=np.exp(2j*np.pi/3);N=np.zeros((3,3),complex)
def E(i,j):A=N.copy();A[i,j]=1;return A
R=np.stack([(E(0,0)-E(1,1))/np.sqrt(2),(E(0,1)+E(1,0))/np.sqrt(2),1j*(E(0,1)-E(1,0))/np.sqrt(2),E(0,2),E(1,2),E(2,0),E(2,1)])
Pp=np.diag([1,1,0]);Qq=np.diag([0,0,1]);BP=np.einsum('ij,ajk,bki->ab',Pp,R,R);BQ=np.einsum('ij,ajk,bki->ab',Qq,R,R);I=np.eye(7,dtype=complex);D=np.einsum('aij,bjk,cki->abc',R,R,R)
E0=[(i,j,k) for i,j,k in product(range(7),repeat=3) if (i,j,k)==min((i,j,k),(j,k,i),(k,i,j))];c0,c1,c2=np.asarray(E0,dtype=int).T;
H0=np.array([[0,w],[w*w,0]],complex)
def Ft(q):return np.array([[1,0],[-w**q[0],0],[0,1],[0,-w**q[1]]],complex)
def Xt(j):alpha=-w**j;return np.array([[1,0],[0,1],[0,alpha],[1/alpha,0]],complex)
families=[('L'+str(u)+str(v),Ft((u,v))) for u,v in product(range(3),repeat=2)]+[('S'+str(u),Xt(u)) for u in range(3)]

def Qg(s):
 return np.asarray(sqrtm((s+s.T)/2),complex)
def rotate(t):
 U=np.array([[0,t[0],t[1]],[-t[0],0,t[2]],[-t[1],-t[2],0]],complex);return np.linalg.solve(np.eye(3)-U,np.eye(3)+U)

def basis(A,n):
 u,e,v=np.linalg.svd(A,full_matrices=False)
 if e[n-1]<1e-8 or (len(e)>n and e[n]>1e-7*e[0]):raise ValueError(('rank',e,n))
 return u[:,:n]
def cyc_coeff(A,B):
 return (np.einsum('it,ju,kv->ijktuv',I,A,B)+np.einsum('kt,iu,jv->ijktuv',I,A,B)+np.einsum('jt,ku,iv->ijktuv',I,A,B))[c0,c1,c2,:,:,:].reshape(len(E0),-1)
Eq=cyc_coeff(I[:,5:7],I[:,3:5]);

def calc(kh,lh,fixed,z):
 if not fixed:
  gam=z[0];z=z[1:];alpha=np.exp(np.log(gam+0j)/3);beta=np.exp(np.log(2-gam+0j)/3)
 else:gam=1;alpha=beta=1
 H=np.zeros((4,4),complex);H[:2,:2]=alpha*H0;H[2:,2:]=beta*H0
 U0=np.hstack((H.T@kh,H@lh));
 if abs(np.linalg.det(U0))<1e-8:raise ValueError('not W4')
 C=kh.T@H@lh;K0=Qg(kh.T@H@kh);L0=Qg(lh.T@H@lh);A=np.vstack((K0,np.zeros((1,2))));B=rotate(z[:3])@np.vstack((L0,np.zeros((1,2))));X=z[3:].reshape(2,2);Y=np.linalg.solve(X.T,C-A.T@B);K=np.vstack((A,X,np.zeros((2,2))));L=np.vstack((B,np.zeros((2,2)),Y));M=(np.hstack((BP.T@K,BP@L))@np.linalg.inv(U0)).T
 if max(np.linalg.norm(M@K-kh),np.linalg.norm(M@L-lh))>1e-6:raise ValueError('kernel replay')
 H1=M.T@H@M;SP=BP-H1
 A=basis(SP[:,[0,1,2,5,6]],3);B=basis(SP[[0,1,2,3,4],:].T,3)
 S=D-np.einsum('ia,ib,ic->abc',M,M,M);J=np.hstack((cyc_coeff(A,B),Eq));v=S[c0,c1,c2];x=np.linalg.lstsq(J,v,rcond=1e-10)[0];res=J@x-v
 return res,dict(gamma=[float(gam.real),float(gam.imag)],Mn=float(np.linalg.norm(M)),residual=float(np.linalg.norm(res)),linear_rank=int(np.linalg.matrix_rank(J,tol=1e-8)),k_l=float(abs(np.linalg.det(U0))),K=K,L=L,M=M,ya=X,yb=Y)

def sample(k,l,fixed):
 z=rng.normal(size=7+int(not fixed))+1j*rng.normal(size=7+int(not fixed))*.4
 if not fixed:z[0]+=1
 return z

def real(z):return np.r_[z.real,z.imag]
def comp(x):t=len(x)//2;return x[:t]+1j*x[t:]

def f(k,l,f,x):
 try:r,_=calc(k,l,f,comp(x));return real(r)
 except (ValueError,np.linalg.LinAlgError,RuntimeWarning,FloatingPointError):return np.ones(2*len(E0))*(50+np.linalg.norm(x))
C=[]
for (kn,kh),(ln,lh) in product(families,repeat=2):
 fixed=kn[0]=='S' or ln[0]=='S'
 if a.profile!='all' and a.profile not in kn+ln:continue
 for j in range(a.samples):
  x=sample(kh,lh,fixed)
  try:r,u=calc(kh,lh,fixed,x)
  except (ValueError,np.linalg.LinAlgError):continue
  C.append((u['residual'],kn,ln,fixed,x,kh,lh))
print('samples',len(C),'defined pattern pairs',len(set((kn,ln) for _,kn,ln,*q in C)), 'best',min((o[0] for o in C),default=None),flush=True);o=[];B=1e100;dest=Path(a.out)
for i,(e0,kn,ln,fixed,x,kh,lh) in enumerate(sorted(C,key=lambda q:q[0])[:a.opt]):
 res=least_squares(lambda x:f(kh,lh,fixed,x),real(x),method='lm',max_nfev=a.nfev,ftol=1e-11,gtol=1e-11,xtol=1e-11);z=comp(res.x)
 try:r,u=calc(kh,lh,fixed,z)
 except (ValueError,np.linalg.LinAlgError):continue
 e=u['residual'];
 if e<B:B=e;np.savez_compressed(dest.with_suffix('.best.npz'),K=u['K'],L=u['L'],M=u['M'],phi=u['ya'],psi=u['yb'],pars=z,names=np.array([kn,ln]),residual=e)
 o.append(dict(i=i,pair=[kn,ln],start=e0,end=e,linear_rank=u['linear_rank'],Mn=u['Mn'],gamma=u['gamma'],nfev=res.nfev));print(o[-1],flush=True);dest.write_text(json.dumps(dict(samples=len(C),pairs=len(set((kn,ln) for _,kn,ln,*q in C)),best=B,formula=False,trials=o),indent=2))
