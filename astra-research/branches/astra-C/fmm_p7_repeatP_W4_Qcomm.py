"""Numerical scout and exact-style conditions for the two Q-active pairs in repeated-P W=4."""
from pathlib import Path
H=Path('fmm_p7_repeatP_W4_geometric_relaxation.py').read_text();i0=H.index("p=argparse.ArgumentParser()");i1=H.index('w=np.exp');j=H.index('C=[]\nfor');code=H[:i0]+H[i1:j];exec(code);
p=argparse.ArgumentParser();p.add_argument('--out',required=True);p.add_argument('--samples',type=int,default=3);p.add_argument('--opt',type=int,default=8);p.add_argument('--nfev',type=int,default=70);p.add_argument('--profile',default='all');a=p.parse_args();rng=np.random.default_rng(582);
try:_old=np.load('C-FMM-581-p7-repeatP-W4-geometric-relaxation.best.npz');old=True
except FileNotFoundError:old=False

def rankc(S):
 return S.ravel()[[0,1,2]]-np.array([S[1,1],0,0]);

def comms(K,L,M,phi,psi,H):
 HP=M.T@H@M;SP=BP-HP;S=D-np.einsum('ia,ib,ic->abc',M,M,M);Khat=M@K;Lhat=M@L;
 # q-lifts t(q) and p-lifts z(p) in respective annihilators of P-only families.
 T0=np.vstack((L[:3,:],np.zeros((4,2))));Z0=np.vstack((K[:3,:],np.zeros((4,2))));YY=I[:,5:7];XX=I[:,3:5];A=HP.T@T0-BP@L;B=HP@Z0-BP.T@K;
 bt=np.linalg.lstsq(A,-HP.T@YY,rcond=1e-10)[0];at=np.linalg.lstsq(B,-HP@XX,rcond=1e-10)[0];qt=YY+T0@bt;pt=XX+Z0@at
 assert np.linalg.norm((qt.T@SP)[:,[0,1,2,5,6]])<1e-6 and np.linalg.norm((SP@pt)[[0,1,2,3,4],:])<1e-6
 AA=K@np.linalg.inv(phi);BB=L@np.linalg.inv(psi);
 ome=[]
 for b in K.T:ome.append(np.einsum('ijk,iu,j,kv->vu',S,AA,b,qt))
 for b in L.T:ome.append(np.einsum('ijk,i,jv,ku->vu',S,b,BB,pt))
 ome.append(qt.T@SP@pt)
 N=np.stack([rankc(X) for X in ome]);
 return N,ome

def residual(kn,kh,ln,lh,fixed,z):
 r,U=calc(kh,lh,fixed,z);gamma=complex(*U['gamma']);alpha=1 if fixed else np.exp(np.log(gamma+0j)/3);beta=1 if fixed else np.exp(np.log(2-gamma+0j)/3);H=np.zeros((4,4),complex);H[:2,:2]=alpha*H0;H[2:,2:]=beta*H0;
 N,X=comms(U['K'],U['L'],U['M'],U['ya'],U['yb'],H);J=[]
 for i,j in __import__('itertools').combinations(range(len(N)),2):J.extend(np.cross(N[i,:],N[j,:]));
 return r,np.asarray(J),U

def f(kn,kh,ln,lh,fixed,x):
 try:r,N,U=residual(kn,kh,ln,lh,fixed,comp(x));v=np.r_[r,N*0.25];return real(v)
 except (ValueError,np.linalg.LinAlgError,AssertionError):return np.ones(2*(len(E0)+30))*(100+np.linalg.norm(x))
Cand=[]
for (kn,kh),(ln,lh) in product(families,repeat=2):
 fixed=kn[0]=='S' or ln[0]=='S'
 if a.profile!='all' and a.profile not in kn+ln:continue
 for j in range(a.samples+1):
  if j==a.samples:
   if not old or [kn,ln]!=_old['names'].tolist():continue
   z=_old['pars']
  else:z=sample(kh,lh,fixed)
  try:r,N,U=residual(kn,kh,ln,lh,fixed,z)
  except (ValueError,np.linalg.LinAlgError,AssertionError):continue
  e=np.linalg.norm(np.r_[r,N*.25]);Cand.append((e,kn,kh,ln,lh,fixed,z,float(np.linalg.norm(r)),float(np.linalg.norm(N))))
print('samples',len(Cand),'pairs',len(set((kn,ln) for _,kn,k,ln,*q in Cand)),flush=True);out=[];B=1e100;dest=Path(a.out)
for i,r in enumerate(sorted(Cand,key=lambda q:q[0])[:a.opt]):
 e0,kn,kh,ln,lh,fixed,z,r0,n0=r;res=least_squares(lambda x:f(kn,kh,ln,lh,fixed,x),real(z),method='lm',max_nfev=a.nfev,ftol=1e-11,gtol=1e-11,xtol=1e-11);z=comp(res.x)
 try:r,N,U=residual(kn,kh,ln,lh,fixed,z)
 except (ValueError,np.linalg.LinAlgError,AssertionError):continue
 e=float(np.linalg.norm(res.fun));
 if e<B:B=e;np.savez_compressed(dest.with_suffix('.best.npz'),K=U['K'],L=U['L'],M=U['M'],pars=z,names=np.array([kn,ln]),residual=e)
 out.append(dict(i=i,pair=[kn,ln],start=e0,end=e,linear=float(np.linalg.norm(r)),commutator=float(np.linalg.norm(N)),Mn=U['Mn'],gamma=U['gamma'],nfev=res.nfev));print(out[-1],flush=True);dest.write_text(json.dumps(dict(samples=len(Cand),best=B,formula=False,trials=out),indent=2))
