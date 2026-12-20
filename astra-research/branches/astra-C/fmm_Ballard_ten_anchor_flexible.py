"""Constructive pilot: solve the free inside block of projections with vanishing overlap."""
from pathlib import Path
H=Path('fmm_Ballard_ten_anchor_constructive.py').read_text();i0=H.index("D=json.loads(Path(a.source)");tail=H[i0:];exec(H[:i0]);
from scipy.optimize import least_squares
from sympy import Rational
from fractions import Fraction

def gauge(F,k):
 b,c=F.shape;D=F[:k,k:];E=F[k:,:k];Z=F[k:,k:];Q=[]
 if any(Z):return Q
 if any(D) and any(E):raise AssertionError()
 if any(D):
  j=next(j for j in range(D.cols) if any(D[:,j]));v=D[:,j];Q=[v*Matrix.eye(k)[i,:] for i in range(k)]
 elif any(E):
  j=next(j for j in range(E.rows) if any(E[j,:]));v=E[j,:];Q=[Matrix.eye(k)[:,i]*v for i in range(k)]
 return Q

def eq_comm(C,G):
 n=len(C);d=C[0].rows;r=[len(q) for q in G];o=np.cumsum([0]+r);m=sum(r);
 X0=np.asarray([q.tolist() for q in C],dtype=float);DZ=[]
 for U in G:DZ.append(np.asarray([q.tolist() for q in U],dtype=float).reshape(-1,d,d));
 IJ=list(combinations(range(n),2));
 def mats(x):return np.asarray([a+np.einsum('t,tij->ij',x[o[i]:o[i+1]],DZ[i]) for i,a in enumerate(X0)])
 def f(x):
  Q=mats(x);return np.asarray([Q[i]@Q[j]-Q[j]@Q[i] for i,j in IJ]).ravel()
 def jac(x):
  Q=mats(x);J=np.zeros((len(IJ),d*d,m))
  for p0,(i,j) in enumerate(IJ):
   for s,A in enumerate(DZ[i]):J[p0,:,o[i]+s]=(A@Q[j]-Q[j]@A).ravel()
   for s,A in enumerate(DZ[j]):J[p0,:,o[j]+s]=(Q[i]@A-A@Q[i]).ravel()
  return J.reshape(-1,m)
 if not m:return ([] if np.linalg.norm(f([]))<1e-10 else None),float(np.linalg.norm(f([]))),'rigid'
 x=symbols('g:'+str(m))
 for i in range(n):
  if G[i] or len(C[i].eigenvals())<d:continue
  H=[C[j]+sum((x[o[j]+t]*u for t,u in enumerate(U)),zero(d,d)) for j,U in enumerate(G)]
  pol=[z for A in H for z in list(A*C[i]-C[i]*A) if z]
  if not pol:return [Rational(0)]*m,0.,'rigid-linear'
  sol=__import__('sympy').linsolve(pol,x)
  if not sol:return None,1e100,'rigid-incompatible'
  v=list(next(iter(sol)));R={s:0 for z in v for s in z.free_symbols};v=[z.subs(R) for z in v];return v,0.,'rigid-linear'
 if not m:return ([] if np.linalg.norm(f([]))<1e-10 else None),float(np.linalg.norm(f([]))),'rigid'
 best=1e100
 for j in range(7):
  x0=np.zeros(m) if not j else np.array([rng.gauss(0,j/2) for _ in range(m)]);res=least_squares(f,x0,jac=jac,method='lm',max_nfev=220,xtol=1e-12,gtol=1e-12,ftol=1e-12);e=float(np.linalg.norm(res.fun));best=min(best,e)
  if e<1e-9:
   v=[Rational(Fraction(float(u)).limit_denominator(10000)) for u in res.x];H=[C[j]+sum((v[o[j]+t]*u for t,u in enumerate(U)),zero(d,d)) for j,U in enumerate(G)];
   if all(A*B==B*A for A,B in combinations(H,2)):return v,e,'rationalized'
 return None,best,'numerical'

def slice_bases(T,Y,k,pool):
 d=len(T);b,c=T[0].shape;skip=set();q0=list(range(len(pool)));common=0;best=1e100;trials={}
 for try0 in range(a.bases):
  q=q0.copy()
  if try0:rng.shuffle(q)
  V=Matrix.hstack(*[Matrix(pool[j][0]) for j in q]);J=list(V.rref()[1]);assert len(J)==d-1
  K=tuple(sorted(q[j] for j in J))
  if K in skip:continue
  skip.add(K);V=V[:,J];V1=V.inv();F=[pool[q[j]][1].copy() for j in J];S0=[(sum((V[i,j]*Y[i+1] for i in range(d-1)),zero(b,c))-F[j])[:k,:k] for j in range(d-1)];
  G=[gauge(U,k) for U in F];V0,e,kind=eq_comm(S0,G);best=min(best,e);trials[kind]=trials.get(kind,0)+1
  if V0 is None:continue
  common+=1;pos=0
  for j,U in enumerate(G):
   S=sum((V0[pos+t]*M for t,M in enumerate(U)),zero(k,k));pos+=len(U);F[j][:k,:k]-=S
  S=[(Y[i]-sum((V1[j,i-1]*F[j] for j in range(len(F))),zero(b,c)))[:k,:k] for i in range(1,d)];assert all(A*B==B*A for A,B in combinations(S,2));
  for _ in range(6):
   A=sum((rng.randint(-3,3)*t for t in S),zero(k,k));E=A.eigenvects();
   if len(E)!=k or any(not v.is_Rational for v,j,L in E):continue
   R=Matrix.hstack(*[L[0] for _,_,L in E]);L=R.inv();J0=[L*A*R for A in S];
   if any(x!=Matrix.diag(*x.diagonal()) for x in J0):continue
   return (V1,F,R,L,J0),len(skip),common
 print('completion_summary',len(skip),common,best,trials,flush=True)
 return None,len(skip),common
exec(tail)
