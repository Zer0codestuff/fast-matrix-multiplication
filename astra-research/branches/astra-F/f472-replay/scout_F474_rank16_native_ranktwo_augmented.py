"""Simultaneous p-adic rank16 lift with all 16 native factors constrained to physical rank two."""
from pathlib import Path
from itertools import product,combinations,permutations
from fractions import Fraction as Q
from math import prod
import sys,json,numpy as np
from flint import fmpq as Qf,fmpq_mat as Qm,nmod_mat as M
p=Path(__file__).parent
P=p/'scout_F472_six_D948_rank16_lifting.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('CC=piv(K);RR=')[0],str(P),'exec'),H)
J=H['J'];B=H['B'];A=H['A'];K0=H['K'];p0=H['p0'];Y0=H['Y0'];BQ=H['BQ'];mod=H['mod'];atoms=H['atoms'];coeff=H['coeff'];target=H['target'];depth=H['depth'];rat=H['rat'] if 'rat'in H else None
IX=list(product(range(16),repeat=3))
axes=H['axes']
T0=target((Q(-1),)*6,IX)
fidx=[]
def q(x):return Q(int(x.numerator),int(x.denominator))
def ff(x):return Qf(x.numerator,x.denominator)
def sq(x):return fidx
for a in range(3):
 b,c=(a+1)%3,(a+2)%3
 N=[]
 for i in range(16):
  M0=[]
  for j,k in product(range(16),repeat=2):
   x=[0]*3;x[a],x[b],x[c]=i,j,k;M0.append(256*x[0]+16*x[1]+x[2])
  N.append(M0)
 X=np.array([[mod(T0[j])for j in N[i]]for i in axes[a]],dtype=np.int64)
 C=H['piv'](X);assert len(C)==8
 fidx.append([[r[j]for j in C]for r in N])
def maps(t,T=None):
 if T is None:T=target(t,IX)
 W=[]
 for a in range(3):
  B=Qm([[ff(T[i])for i in l]for l in fidx[a]])
  I=Qm([[B[j,k]for k in range(8)]for j in axes[a]]).inv()
  L=B*I
  W.append([[q(L[j,k])for k in range(8)]for j in range(16)])
 return W,T
L0,T0=maps((Q(-1),)*6,T0)
def native(Z,L):
 return [[[sum(x*y for x,y in zip(r,s[a]))for r in L[a]]for a in range(3)]for s in atoms(Z)]
X=native(BQ,L0)
P0=[]
for s in X:
 z=[]
 for a,u in enumerate(s):
  R,C=next((r,c)for r,c in product(combinations(range(4),2),repeat=2)
           if mod(u[4*r[0]+c[0]]*u[4*r[1]+c[1]]-u[4*r[0]+c[1]]*u[4*r[1]+c[0]]))
  z.append((R,C))
 P0.append(z)
AA=[]
for j,s in enumerate(P0):
 for a,(r,c)in enumerate(s):
  for i,k in product(range(4),repeat=2):
   if i in r or k in c:continue
   rr=r+(i,);q0=c+(k,)
   AA.append((j,a,[[4*z+w for w in q0]for z in rr]))
assert len(AA)==192
S0=[(s,1 if sum(s[i]>s[j]for i,j in combinations(range(3),2))%2==0 else -1)for s in permutations(range(3))]
def minors(X):
 return [sum(c*prod(X[j][a][v[i][s[i]]]for i in range(3))for s,c in S0)for j,a,v in AA]
assert not any(minors(X))
K=[]
for j,a,v in AA:
 W=X[j][a]
 Z=[0]*len(J)
 for h,(r,b,k)in enumerate(J):
  if r!=j or b!=a:continue
  Z[h]=mod(sum(c*L0[a][v[i][s[i]]][k]*prod(W[v[g][s[g]]]for g in range(3)if g!=i)for s,c in S0 for i in range(3)))
 K.append(Z)
K=np.concatenate([K0,np.array(K,dtype=np.int64)])
CC=H['piv'](K);RR=H['piv'](K[:,CC].T)
V=M(K[np.ix_(RR,CC)].tolist(),p0).inv()
V=np.array([int(x)for x in V.entries()],dtype=np.int64).reshape(len(CC),len(CC))
FF=[i for i in range(len(J))if i not in CC]
DT=np.zeros(len(J),np.int64)
if len(FF)==1:
 DT[FF]=1;DT[CC]=-(V@K[RR,FF[0]])%p0
 assert not np.any((K@DT)%p0)
print('augmented' ,p0,'normalized rank',len(CC),'of',len(J), 'free count',len(FF),[(i,J[i],str(BQ[i]))for i in FF],flush=True)
def rat(x,M):
 x%=M;lim=H['isqrt'](M//2)
 if x<=lim:return Q(x)
 if M-x<=lim:return Q(x-M)
 a,b=M,x;c,d=0,1
 while abs(b)>lim:
  w=a//b;a,b=b,a-w*b;c,d=d,c-w*d
 if not d or abs(d)>lim or H['gcd'](abs(b),abs(d))!=1 or (b-x*d)%M:raise ValueError
 return Q(b,d)
def hit(t,free=None,force=None):
 X0=target(t,H['P0']);L,_=maps(t);X=X0+[Q(0)]*len(AA)
 Y=Y0[:];m=p0
 for n in range(1,depth+1):
  u=np.array([mod(((BQ[i]if free is None else free[i])-Y[i])/m)for i in FF],dtype=np.int64)
  F=coeff(Y)+minors(native(Y,[[[mod(v,m*p0)for v in r]for r in a]for a in L]))
  assert all(mod(x-y,m)==0 for x,y in zip(X,F))
  y=np.array([mod((x-v)/m)for x,v in zip(X,F)],dtype=np.int64)
  b=(y-K[:,FF]@u)%p0
  z=V@b[RR]%p0
  W=(K[:,CC]@z-b)%p0
  if np.any(W):
   return dict(status='obstruction in fixed free section',level=n+1,bad=int(np.count_nonzero(W)),bad_Brent=int(np.count_nonzero(W[:512]))),None
  if force is not None:
   i,w=force
   U=np.zeros(len(J),np.int64);U[CC]=z;U[FF]=u
   v=mod((w-Y[i])/m)
   k=int(v-U[i])*pow(int(DT[i]),-1,p0)%p0
   U=(U+k*DT)%p0
   z,u=U[CC],U[FF]
  for i,q in zip(CC,z):Y[i]+=m*int(q)
  for i,q in zip(FF,u):Y[i]+=m*int(q)
  m*=p0
  if n%4==0:
   try:W=[rat(x,m)for x in Y]
   except ValueError:continue
   if coeff(W)+minors(native(W,L))==X:return dict(status='exact rational',level=n+1),atoms(W)
 return dict(status='no rational reconstruction',level=depth+1),None
Z=[]
for t0 in [tuple(int(i==j)for i in range(6))for j in range(6)]+[(1,1,1,1,1,1),(1,2,3,4,5,6)]:
 t=tuple(Q(-1+2*p0*u)for u in t0)
 S,P=hit(t)
 print(t0,'probe',S,flush=True)
 Z.append(dict(u=t0,t=list(map(str,t)),test=S,slots=P))
(p/f'scout_F474_rank16_augmented_p{p0}.json').write_text(json.dumps(Z,default=str,separators=(',',':'))+'\n')
