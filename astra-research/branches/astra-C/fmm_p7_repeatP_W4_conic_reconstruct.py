"""Constructive p7 repeated-P/W=4: recover P-only factors from a cubic on the K-cubic conic."""
from pathlib import Path
H=Path('fmm_p7_repeatP_W4_constructive.py').read_text();i0=H.index("\np=argparse.ArgumentParser()");i1=H.index('EE=np.array');j=H.index('\nC=[]\nfor');base=H[:i0]+"\n"+H[i1:j];exec(base)
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--samples',type=int,default=3);p.add_argument('--opt',type=int,default=10);p.add_argument('--nfev',type=int,default=100);p.add_argument('--profile',default='all');p.add_argument('--penalty',type=float,default=.02);a=p.parse_args();rng=np.random.default_rng(586)
VV=[0,1,2,3,4];WW=[0,1,2,5,6];
def conic(kh,lh,fixed,z):
 SI,M,K,L,gam=geom(kh,lh,fixed,z);SP=SI-BQ;AP0=basis(SP[:,WW],3);C1=M.T@(kh[:,0]**2);C2=M.T@(kh[:,1]**2);C3=np.einsum('ij,jk,aki->a',np.einsum('a,aij->ij',K[:,0],R),np.einsum('a,aij->ij',K[:,1],R),R);
 C=np.column_stack((C1,C2,C3))[VV,:];G=np.linalg.lstsq(AP0[VV,:],C,rcond=1e-10)[0];AP=AP0@G
 if np.linalg.norm(AP[VV,:]-C)>1e-6 or np.linalg.svd(G,compute_uv=False)[-1]<1e-7:raise ValueError('lost conic basis')
 BP0=np.linalg.lstsq(AP[VV,:],SP[VV,:],rcond=1e-10)[0];S=BP0@K;u,v=S.T;
 # q(t)=w(t)·[v−t u], w(t)=(-1,t²,-t) in the C1,C2,Z coefficient basis.
 poly=np.array([-u[1],v[1]+u[2],u[0]-v[2],-v[0]],complex);nz=np.flatnonzero(np.abs(poly)>max(1e-10,1e-10*np.linalg.norm(poly)))
 if not len(nz):raise ValueError('cubic identically zero')
 infinity=nz[0];roots=np.roots(poly[nz[0]:]);
 if len(roots)+infinity!=3 or infinity>1:raise ValueError('small root support')
 WW0=[]
 for x in roots:
  q=np.array([-1,x*x,-x],complex);WW0.append(q/np.linalg.norm(q));
 if infinity:WW0.append(np.array([0,1,0],complex));
 Z=np.asarray(WW0);sv0=np.linalg.svd(Z,compute_uv=False)[-1]
 if sv0<1e-7:raise ValueError('duplicated conic root')
 B1=Z@BP0;A1=AP@np.linalg.inv(Z);AQ,BQ0,_,ns=factor(SI);A=np.column_stack((A1,AQ[:,3:]));B=np.vstack((B1,BQ0[3:,:]));
 P0=(np.einsum('it,jv,vk->ijkvt',I,A,B)+np.einsum('kt,iv,vj->ijkvt',I,A,B)+np.einsum('jt,kv,vi->ijkvt',I,A,B))[e0,e1,e2,:,:].reshape(len(EE),-1)
 T0=(D-np.einsum('ia,ib,ic->abc',M,M,M))[e0,e1,e2];h=np.linalg.lstsq(P0,T0,rcond=1e-11)[0];res=P0@h-T0;
 return res,dict(M=M,K=K,L=L,roots=roots,poly=poly,gam=gam,h=h,A=A,B=B,values=ns,conicsv=sv0)

def f(kh,lh,fixed,x):
 try:r,U=conic(kh,lh,fixed,comp(x));o=np.linalg.svd(U['M'],compute_uv=False)[-1];j=np.linalg.svd(np.hstack((U['K'],U['L'])),compute_uv=False)[-1];v=np.r_[real(r),a.penalty*max(0,.1-o),a.penalty*max(0,.1-j),.0001*max(0,np.linalg.norm(U['h'])-30)];return v
 except (ValueError,np.linalg.LinAlgError,AssertionError):return np.ones(2*len(EE)+3)*(2+np.linalg.norm(x))

C=[]
for (kn,kh),(ln,lh) in product(families,repeat=2):
 fixed=kn[0]=='S' or ln[0]=='S'
 if a.profile!='all' and a.profile not in kn+ln:continue
 for j in range(a.samples):
  x=sample(kh,lh,fixed)
  try:r,u=conic(kh,lh,fixed,x)
  except (ValueError,np.linalg.LinAlgError,AssertionError):continue
  C.append((float(np.linalg.norm(r)),kn,ln,fixed,x,kh,lh))
print('samples',len(C),'defined pattern pairs',len(set((kn,ln) for _,kn,ln,*q in C)), 'best',min((o[0] for o in C),default=None),flush=True);o=[];B0=1e100;dest=Path(a.out)
for i,(start,kn,ln,fixed,z,kh,lh) in enumerate(sorted(C,key=lambda q:q[0])[:a.opt]):
 res=least_squares(lambda x:f(kh,lh,fixed,x),real(z),method='lm',max_nfev=a.nfev,ftol=1e-11,gtol=1e-11,xtol=1e-11);z=comp(res.x)
 try:r,U=conic(kh,lh,fixed,z)
 except (ValueError,np.linalg.LinAlgError,AssertionError):continue
 e=float(np.linalg.norm(r));
 if e<B0:B0=e;np.savez_compressed(dest.with_suffix('.best.npz'),K=U['K'],L=U['L'],M=U['M'],A=U['A'],B=U['B'],g=U['h'],pars=z,names=np.array([kn,ln]),residual=e,roots=U['roots'])
 o.append(dict(i=i,pair=[kn,ln],start=start,end=e,sv_floor=float(np.linalg.svd(U['M'],compute_uv=False)[-1]),Mn=float(np.linalg.norm(U['M'])),conicsv=float(U['conicsv']),gn=float(np.linalg.norm(U['h'])),gamma=[float(U['gam'].real),float(U['gam'].imag)],nfev=res.nfev));print(o[-1],flush=True);dest.write_text(json.dumps(dict(samples=len(C),best=B0,formula=False,trials=o),indent=2))
