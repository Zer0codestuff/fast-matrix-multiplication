"""Numerical characteristic-zero rank-13 scouting, with exact rational recovery gate."""
import argparse,collections,itertools,json,math,time
from fractions import Fraction
import numpy as np
import scipy.optimize
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=80);p.add_argument('--nfev',type=int,default=180);p.add_argument('--mode',choices=['core','five'],default='core')
a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
O=json.load(open(N));I=json.load(open('FMM-A787-unrestricted-active-14-rank.json'))['component']
if a.mode=='five':I=I+[113,170,172,178,188]
R=len(I)-1;G=[];C=[];MR=[]
for t in 'uvw':
 M=sp.Matrix([O[t][i]for i in I])
 rk=M.rank();_,K=M.rref();assert len(K)==rk
 P=M[:,list(K)]
 _,J=P.T.rref();B=M[list(J),:];X=P[list(J),:].inv()*B
 assert P*X==M
 G.append(np.asarray(P.tolist(),dtype=float))
 C.append([[int(z)for z in row]for row in P.tolist()]);MR.append(X)
D=tuple(X.shape[1]for X in G);T=np.einsum('ri,rj,rk->ijk',*G)
print('target',a.mode,'dimensions',D,'target rank search',R,'target norm',np.linalg.norm(T),flush=True)
rng=np.random.default_rng(719215)
deadline=time.monotonic()+a.seconds;out=[];hit=None
orders=sorted(range(len(I)),key=lambda i:(math.prod(float(np.linalg.norm(W[i]))for W in G),I[i]))
def success(rows):
 # Accept only exact rational reconstruction, never a small least-squares number.
 dims=tuple(len(W[0]) for W in rows)
 for cap in [1,2,3,4,6,8,12,16,24,32,48,64,96,128,256,1024]:
  W=[[[Fraction(float(z)).limit_denominator(cap)for z in v]for v in A0]for A0 in rows]
  H={}
  for i,j,k in itertools.product(*(range(d)for d in dims)):
   x=sum((u[i]*v[j]*w[k]for u,v,w in zip(*W)),Fraction(0))
   if x!=int(T[i,j,k]):break
  else:
   Q=[]
   for V,X in zip(W,MR):
    U=sp.Matrix([[sp.Rational(z.numerator,z.denominator)for z in v]for v in V])*X
    Q.append([[str(z)for z in v]for v in U.tolist()])
   for m,k in enumerate('uvw'):H[k]=[v for i,v in enumerate(O[k])if i not in set(I)]+Q[m]
   if len(H['u'])>312:raise AssertionError
   # Direct physical block verification by exact fractional accumulation.
   A={}
   for term in zip(*[H[k]for k in 'uvw']):
    V=[[(i,Fraction(x))for i,x in enumerate(v)if Fraction(x)]for v in term]
    for ((i,x),(j,y),(k,z)) in itertools.product(*V):
     t=(i,j,k);A[t]=A.get(t,Fraction(0))+x*y*z
   A={k:x for k,x in A.items()if x}
   assert A=={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
   H.update(n=O['n'],m=len(H['u']))
   f=f'FMM-A836-exact-Q-779-rank{len(H["u"])}-{a.mode}.json'
   with open(f,'x')as file:json.dump(H,file,separators=(',',':'));file.write('\n')
   return f,cap
 return None
for q,drop in enumerate(orders):
 if time.monotonic()>deadline:break
 J=[i for i in range(len(I))if i!=drop]
 W=[V[J].copy()for V in G];A,B,Cc=W
 ga=np.argmax(abs(A),axis=1);gb=np.argmax(abs(B),axis=1)
 for i in range(R):
  f,h=A[i,ga[i]],B[i,gb[i]];assert f*h
  A[i]/=f;B[i]/=h;Cc[i]*=f*h
 p0=[];layout=[]
 for ax,X in enumerate(W):
  for i in range(R):
   for j in range(D[ax]):
    if (ax==0 and ga[i]==j)or (ax==1 and gb[i]==j):continue
    p0.append(X[i,j]);layout.append((ax,i,j))
 p0=np.array(p0)
 layouts=np.asarray(layout,dtype=int);Aind=[];ixj=[]
 for i in range(3):
  v=layouts[:,0]==i
  Aind.append((layouts[v,1],layouts[v,2]));ixj.append(np.where(v)[0])
 def unpack(x):
  V=[Y.copy()for Y in W]
  for i in range(3):V[i][Aind[i]]=x[ixj[i]]
  return V
 def fun(x):
  if time.monotonic()>deadline:raise TimeoutError
  return (np.einsum('ri,rj,rk->ijk',*unpack(x))-T).ravel()
 def jac(x):
  if time.monotonic()>deadline:raise TimeoutError
  A,B,C1=unpack(x);W0=np.zeros((*D,len(x)))
  BC=np.einsum('ri,rj->rij',B,C1);AC=np.einsum('ri,rj->rij',A,C1);AB=np.einsum('ri,rj->rij',A,B)
  for col,(s,i,j) in enumerate(layout):
   if s==0:W0[j,:,:,col]=BC[i]
   if s==1:W0[:,j,:,col]=AC[i]
   if s==2:W0[:,:,j,col]=AB[i]
  return W0.reshape((-1,len(x)))
 try:
  r=scipy.optimize.least_squares(fun,p0,jac=jac,method='lm',max_nfev=a.nfev,ftol=1e-12,xtol=1e-12,gtol=1e-12,x_scale='jac')
 except TimeoutError:break
 err=float(np.linalg.norm(r.fun));rows=unpack(r.x)
 info=dict(drop=I[drop],rank=R,status=int(r.status),nfev=int(r.nfev),residual=err,max_factor=float(max(abs(x).max()for x in rows)),success=None)
 if err<1e-8:
  info['success']=hit=success(rows)
 out.append(info);print(info,flush=True)
 if hit:break
with open(f'FMM-A836-Q-rank-probe-{a.mode}.json','x')as f:
 json.dump(dict(packet=I,dimensions=D,trial=out,verified=hit),f,indent=2);f.write('\n')
