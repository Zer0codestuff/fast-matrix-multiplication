"""Simultaneous odd-prime Hensel probe of the 16-term D948 paired core chart."""
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
from hashlib import sha256
from math import gcd,isqrt,prod
import sys,json,numpy as np
from flint import nmod_mat as M
p=Path(__file__).parent
P=p.parent.parent/'astra-D'
def read(n,h):
 raw=(P/n).read_bytes();assert sha256(raw).hexdigest()==h
 return json.loads(raw)
B=read('verify-D1069-DPS48-independent-vertex-integral-laurent.json','312a1df20bdeadfa028686db21a9a0b5c38dcf2af683718e983e7ce0b109f6d7')['slot_factors']
D=read('verify-D948-DPS48-explicit-palette-torus.json','63a28cf23bed1f55bbffc782130f9f39b55c40c7b2fdf5ee52c3a303cccb1dd8')['per_vertex']
E=read('verify-D956-DPS48-exterior-exceptional-divisor.json','8b1eb952b655421c83ba79f5eb67e2a111d8a43edaade6c5b4f636ebf9011458')['axes']
axes=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['physical_coordinate_slices']
IX=list(product(range(8),repeat=3))
P0=list(product(*axes))
N={(4*i+j,4*j+k,4*k+i)for i,j,k in product(range(4),repeat=3)}
C0=(-1,-2,-1,-2,-1,-2)
p0=int(sys.argv[1])if len(sys.argv)>1 else 101
depth=int(sys.argv[2])if len(sys.argv)>2 else 44
A=[[[Q(sum(v*(-1)**sum(g)for g,v in L),prod(x**n for x,n in zip(C0,e)))for e,L in a]for a in s]for s in B[32:]]
def mod(u,m=p0):
 q=Q(u);return q.numerator*pow(q.denominator,-1,m)%m
def mat(A,B):return [sum(A[4*i+k]*B[4*k+j]for k in range(4))for i,j in product(range(4),repeat=2)]
def tp(A):return [A[4*j+i]for i,j in product(range(4),repeat=2)]
def pp(f,x,y):
 z=Q(0)
 for s in f.replace(' ','').replace('-', '+-').split('+'):
  if not s:continue
  q=Q(-1 if s.startswith('-')else 1)
  for v in s.lstrip('-').split('*'):
   if v=='x':q*=x
   elif v=='y':q*=y
   elif v.startswith('x^'):q*=x**int(v[2:])
   elif v.startswith('y^'):q*=y**int(v[2:])
   else:q*=Q(v)
  z+=q
 return z
def target(t,xyz=P0):
 V=[]
 for a,(x,y) in enumerate(zip(t[::2],t[1::2])):
  f=E[a];b=sum(f['gauge_right_idempotent'],[]);u=x-1
  G=[u*(i%5==0)+(1-u)*z for i,z in enumerate(b)]
  H=[Q(i%5==0)+(u-1)*z for i,z in enumerate(b)]
  W=[]
  for s in D[a]['slot_projectors']:
   q=u*pp(s['trace_denominator'],x,y)
   z=[pp(g,x,y)for g in s['outer_numerator']]
   if f['transpose_for_sparse']:z=tp(z)
   z=mat(mat(G,z),H)
   if f['transpose_for_sparse']:z=tp(z)
   W.append([w/q for w in z])
  V.append(W)
 U=[]
 for i,j,k in xyz:
  a,l=divmod(i,4);b,n=divmod(j,4);c,w=divmod(k,4)
  U.append(int((i,j,k)in N)-sum(h[4*a+w]*s[4*b+l]*t[4*c+n]for h,s,t in zip(*V)))
 return U
B=[[[s[a][k]for k in axes[a]]for a in range(3)]for s in A]
Piv=[]
for s in B:
 k,l=[next(j for j,x in enumerate(a)if mod(x))for a in s[:2]]
 a,b=s[0][k],s[1][l]
 s[0]=[x/a for x in s[0]];s[1]=[x/b for x in s[1]];s[2]=[x*a*b for x in s[2]]
 Piv.append([k,l])
J=[(i,a,k)for i in range(16)for a in range(3)for k in range(8)if not(a<2 and k==Piv[i][a])]
Y0=[mod(B[i][a][k])for i,a,k in J];BQ=[B[i][a][k]for i,a,k in J]
def atoms(Z):
 A=[[[1]*8 for a in range(3)]for i in range(16)]
 for (i,a,k),x in zip(J,Z):A[i][a][k]=x
 return A
def coeff(Y):
 S=atoms(Y)
 return [sum(a[i]*b[j]*c[k]for a,b,c in S)for i,j,k in IX]
Base=coeff(BQ)
assert target((Q(-1),)*6)==Base
U0=atoms(Y0)
K=np.array([[int(x[a]==k)*prod(U0[i][b][x[b]]for b in range(3)if b!=a)%p0 for i,a,k in J]for x in IX],dtype=np.int64)
def piv(A):
 L,r=M(A.tolist(),p0).rref();Q0=[]
 for i in range(r):Q0.append(next(j for j in range(L.ncols())if L[i,j]))
 return Q0
CC=piv(K);RR=piv(K[:,CC].T)
V=M(K[np.ix_(RR,CC)].tolist(),p0).inv()
V=np.array([int(x)for x in V.entries()],dtype=np.int64).reshape(len(CC),len(CC))
FF=[i for i in range(len(J))if i not in CC]
print('p',p0,'normalized rank',len(CC),'of',len(J), 'free count',len(FF),flush=True)
def rat(x,M):
 x%=M;lim=isqrt(M//2)
 if x<=lim:return Q(x)
 if M-x<=lim:return Q(x-M)
 a,b=M,x;c,d=0,1
 while abs(b)>lim:
  w=a//b;a,b=b,a-w*b;c,d=d,c-w*d
 if not d or abs(d)>lim or gcd(abs(b),abs(d))!=1 or (b-x*d)%M:raise ValueError
 return Q(b,d)
def hit(t):
 X=target(t)
 assert all(mod(x)==mod(v)for x,v in zip(X,Base))
 Y=Y0[:];m=p0
 for n in range(1,depth+1):
  u=np.array([mod((BQ[i]-Y[i])/m)for i in FF],dtype=np.int64)
  F=coeff(Y)
  assert all(mod(x-y,m)==0 for x,y in zip(X,F))
  y=np.array([mod((x-v)/m)for x,v in zip(X,F)],dtype=np.int64)
  b=(y-K[:,FF]@u)%p0
  z=V@b[RR]%p0
  H=(K[:,CC]@z-b)%p0
  if np.any(H):
   return dict(status='obstruction in fixed free section',level=n+1,bad=int(np.count_nonzero(H))),None
  for i,q in zip(CC,z):Y[i]+=m*int(q)
  for i,q in zip(FF,u):Y[i]+=m*int(q)
  m*=p0
  if n%4==0:
   try:W=[rat(x,m)for x in Y]
   except ValueError:continue
   if coeff(W)==X:return dict(status='exact rational',level=n+1,word_modulus=str(m),raw=[str(v)for v in Y]),atoms(W)
 return dict(status='no rational reconstruction',level=depth+1,word_modulus=str(m),raw=[str(v)for v in Y]),None
Z=[]
for t0 in [tuple(int(i==j)for i in range(6))for j in range(6)]+[(1,1,1,1,1,1),(1,2,3,4,5,6)]:
 t=tuple(Q(-1+2*p0*u)for u in t0)
 S,P=hit(t)
 print(t0,'probe',{a:b for a,b in S.items()if a not in ('raw','word_modulus')},flush=True)
 Z.append(dict(u=t0,t=list(map(str,t)),test=S,slots=P,variables=J,pivots=Piv))
(p/f'scout_F472_rank16_simultaneous_p{p0}.json').write_text(json.dumps(Z,default=str,separators=(',',':'))+'\n')
