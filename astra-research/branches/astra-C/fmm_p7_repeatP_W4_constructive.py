"""Numerical construction attempt on the bona fide W=4 ordinary pairs, including GL3 gauge."""
from pathlib import Path
H=Path('fmm_p7_repeatP_W4_geometric_relaxation.py').read_text();i0=H.index("p=argparse.ArgumentParser()");i1=H.index('w=np.exp');j=H.index('C=[]\nfor');code=H[:i0]+H[i1:j];exec(code);
from itertools import combinations
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--samples',type=int,default=2);p.add_argument('--opt',type=int,default=10);p.add_argument('--nfev',type=int,default=130);p.add_argument('--profile',default='all');p.add_argument('--penalty',type=float,default=.035);a=p.parse_args();rng=np.random.default_rng(583)
EE=np.array([i for i in product(range(7),repeat=3) if i==min(i,(i[1],i[2],i[0]),(i[2],i[0],i[1]))],int);e0,e1,e2=EE.T
N0=np.array([(i,j) for i in range(3) for j in range(3) if i!=j],int).T

def geom(kh,lh,fixed,z):
 if not fixed:
  gam=z[0];z=z[1:];alpha=np.exp(np.log(gam+0j)/3);beta=np.exp(np.log(2-gam+0j)/3)
 else:gam=1;alpha=beta=1
 H=np.zeros((4,4),complex);H[:2,:2]=alpha*H0;H[2:,2:]=beta*H0
 U0=np.hstack((H.T@kh,H@lh));
 if abs(np.linalg.det(U0))<1e-8:raise ValueError('not W4')
 C=kh.T@H@lh;K0=Qg(kh.T@H@kh);L0=Qg(lh.T@H@lh);A=np.vstack((K0,np.zeros((1,2))));B=rotate(z[:3])@np.vstack((L0,np.zeros((1,2))));X=z[3:].reshape(2,2);Y=np.linalg.solve(X.T,C-A.T@B);K=np.vstack((A,X,np.zeros((2,2))));L=np.vstack((B,np.zeros((2,2)),Y));M=(np.hstack((BP.T@K,BP@L))@np.linalg.inv(U0)).T
 if max(np.linalg.norm(M@K-kh),np.linalg.norm(M@L-lh))>1e-5:raise ValueError('kernel replay')
 H1=M.T@H@M;SI=BP+BQ-H1
 return SI,M,K,L,gam

def sel(U,n):
 from scipy.linalg import qr
 _,_,p=qr(U,pivoting=True,mode='economic');return list(map(int,p[:n]));
def factor(SI,params=None):
 if params is None:
  i=sel(SI,5);j=sel(SI[:,i].T,5)
 else:i,j,*rest=params
 A=SI[:,i];M=SI[np.ix_(j,i)];B=np.linalg.solve(M,SI[j,:]);Dq=np.linalg.solve(M,BQ[np.ix_(j,i)]);
 assert np.linalg.norm(A@Dq@B-BQ)<1e-5
 a0=np.trace(Dq);a1=(a0*a0-np.trace(Dq@Dq))/2;rt=np.sqrt(a0*a0-4*a1+0j);u=(a0+rt)/2;v=(a0-rt)/2
 if params is not None and abs(u-rest[-1])>abs(v-rest[-1]):u,v=v,u
 if abs(a1)<1e-8 or abs(u-v)<1e-7:raise ValueError('Q degeneracy')
 Id=np.eye(5);Z=Id-(a0/a1)*Dq+(Dq@Dq)/a1;X=Dq@(Dq-v*Id)/(u*(u-v));Y=Dq@(Dq-u*Id)/(v*(v-u));
 if params is None:p0=sel(Z,3);q0=sel(X,1);q1=sel(Y,1)
 else:_,_,p0,q0,q1,_=params
 V=np.hstack((Z[:,p0],X[:,q0],Y[:,q1]));
 if abs(np.linalg.det(V))<1e-9:raise ValueError('bad chart')
 return A@V,np.linalg.solve(V,B),[i,j,p0,q0,q1,u],[u,v]

def fix(M,A,B,U,K,L):
 A=A.copy();B=B.copy();G=np.eye(3,dtype=complex);G[N0[0],N0[1]]=U;A[:,:3]=A[:,:3]@G;B[:3,:]=np.linalg.solve(G,B[:3,:]);
 p0=np.einsum('it,jv,vk->ijkvt',I,A,B)+np.einsum('kt,iv,vj->ijkvt',I,A,B)+np.einsum('jt,kv,vi->ijkvt',I,A,B);
 P=p0[e0,e1,e2,:,:].reshape(len(EE),-1);T=(D-np.einsum('ia,ib,ic->abc',M,M,M))[e0,e1,e2];h=np.linalg.lstsq(P,T,rcond=1e-10)[0];r=P@h-T
 # A positive floor keeps the optimization away from lower-W or coincident-kernel strata.
 vals=np.array([np.linalg.svd(M,compute_uv=False)[-1],np.linalg.svd(np.hstack((K,L)),compute_uv=False)[-1]])
 return r,vals,float(np.linalg.norm(h)),A,B,h

def f(kh,lh,fixed,x,params):
 q=comp(x);z,U=q[:-6],q[-6:];
 try:
  SI,M,K,L,gam=geom(kh,lh,fixed,z);A,B,param,ns=factor(SI,params);r,vals,hh,*_=fix(M,A,B,U,K,L)
  return np.r_[real(r),a.penalty*np.maximum(0,.15-vals),.0002*max(0,hh-30)]
 except (ValueError,np.linalg.LinAlgError,AssertionError):return np.ones(2*len(EE)+3)*(2+np.linalg.norm(x))

C=[]
for (kn,kh),(ln,lh) in product(families,repeat=2):
 fixed=kn[0]=='S' or ln[0]=='S'
 if a.profile!='all' and a.profile not in kn+ln:continue
 for j in range(a.samples):
  x=sample(kh,lh,fixed)
  try:
   SI,M,K,L,gam=geom(kh,lh,fixed,x);A,B,p0,ns=factor(SI);U=np.zeros(6,dtype=complex);J,va,hh,*_=fix(M,A,B,U,K,L)
  except (ValueError,np.linalg.LinAlgError,AssertionError):continue
  C.append((float(np.linalg.norm(J)),kn,ln,fixed,x,kh,lh,p0))
print('samples',len(C),'defined pattern pairs',len(set((kn,ln) for _,kn,ln,*q in C)), 'best',min((o[0] for o in C),default=None),flush=True);o=[];B0=1e100;dest=Path(a.out)
for i,(start_error,kn,ln,fixed,z,kh,lh,p0) in enumerate(sorted(C,key=lambda q:q[0])[:a.opt]):
 x=np.r_[z,np.zeros(6,dtype=complex)];res=least_squares(lambda x:f(kh,lh,fixed,x,p0),real(x),method='lm',max_nfev=a.nfev,ftol=1e-11,gtol=1e-11,xtol=1e-11);q=comp(res.x);z,U=q[:-6],q[-6:]
 try:
  SI,M,K,L,gam=geom(kh,lh,fixed,z);A,B,qp,ns=factor(SI,p0);r,va,hh,AA,BB,gg=fix(M,A,B,U,K,L)
 except (ValueError,np.linalg.LinAlgError,AssertionError):continue
 e=float(np.linalg.norm(r));
 if e<B0:B0=e;np.savez_compressed(dest.with_suffix('.best.npz'),K=K,L=L,M=M,A=AA,B=BB,g=gg,pars=q,names=np.array([kn,ln]),residual=e,vals=va)
 o.append(dict(i=i,pair=[kn,ln],start=start_error,end=e,sv_floor=va.tolist(),Mn=float(np.linalg.norm(M)),gn=hh,gamma=[float(gam.real),float(gam.imag)],nfev=res.nfev));print(o[-1],flush=True);dest.write_text(json.dumps(dict(samples=len(C),best=B0,formula=False,trials=o),indent=2))
