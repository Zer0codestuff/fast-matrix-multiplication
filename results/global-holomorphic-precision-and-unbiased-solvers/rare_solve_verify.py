#!/usr/bin/env python3
from fractions import Fraction as F
from math import sin,cos,pi
from itertools import product
import json
zero=(F(0),F(0));one=(F(1),F(0))
def z(x=0,y=0):return F(x),F(y)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def neg(a):return -a[0],-a[1]
def sub(a,b):return add(a,neg(b))
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def sc(a,t):return a[0]*t,a[1]*t
def cj(a):return a[0],-a[1]
def nm(a):return a[0]**2+a[1]**2
def div(a,b):return sc(mul(a,cj(b)),1/nm(b))
def ssum(a):
 r=zero
 for x in a:r=add(r,x)
 return r
def zeros(n,p):return [[zero for _ in range(p)]for __ in range(n)]
def eye(n):return [[z(i==j) for j in range(n)] for i in range(n)]
def cp(A):return [r[:] for r in A]
def matmul(A,B):return [[ssum(mul(a,b) for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def madd(A,B):return [[add(a,b)for a,b in zip(aa,bb)]for aa,bb in zip(A,B)]
def msub(A,B):return [[sub(a,b)for a,b in zip(aa,bb)]for aa,bb in zip(A,B)]
def msc(A,t):return [[sc(a,t)for a in row]for row in A]
def mmul(A,t):return [[mul(a,t)for a in row]for row in A]
def fn(A):return sum(nm(a) for row in A for a in row)
def inv(A):
 n=len(A);B=[r[:]+e for r,e in zip(A,eye(n))]
 for i in range(n):
  k=next(k for k in range(i,n) if B[k][i]!=zero);B[i],B[k]=B[k],B[i]
  d=B[i][i];B[i]=[div(a,d) for a in B[i]]
  for k in range(n):
   if k!=i:
    c=B[k][i];B[k]=[sub(a,mul(c,b)) for a,b in zip(B[k],B[i])]
 return [r[n:] for r in B]
def scale(a,b,h=F(1,32)):
 g=nm(a)+nm(b);s=F(1)
 while s*s*g>1:s/=2
 while 4*s*s*g<=1:s*=2
 D=1
 while F(1,D)>h/4:D*=2
 lo=D;hi=2*D+1
 while hi-lo>1:
  mid=(hi+lo)//2
  if (s*F(mid,D))**2*g<=1:lo=mid
  else:hi=mid
 s*=F(lo,D)
 assert (1-h)**2<=s*s*g<=(1+h)**2
 return s
def sr(x,t):
 assert x[1]==0
 v=x[0]/t;a=v.numerator//v.denominator;p=v-a
 if p==0:return [(z(a*t),F(1))]
 return [(z(a*t),1-p),(z((a+1)*t),p)]
def roundm(A,t,mask):
 seq=[[(q,w) for q,w in sr(A[i][j],t)]for i,j in mask]
 for ops in product(*seq):
  B=cp(A);p=F(1)
  for (i,j),(q,w) in zip(mask,ops):B[i][j]=q;p*=w
  yield B,p
def pow2ceil(v):
 q=1
 while q<v:q*=2
 return q
t=F(1,2**26);allA=[(0,0),(0,1),(1,0),(1,1)];allB=[(0,0),(1,0)]
def make_trajectory(A,B):
 for A0,pa in roundm(A,t,allA):
  E0=msub(A0,A)
  for B0,pb in roundm(B,t,allB):
   F0=msub(B0,B)
   a,b=A0[0][0],A0[1][0];s=scale(a,b);T=[[sc(a,s),sc(b,s)],[sc(neg(b),s),sc(a,s)]]
   Ti=inv(T);A1=matmul(T,A0);B1=matmul(T,B0);assert A1[1][0]==zero
   for R,pr in roundm(A1,t,[(0,0),(0,1),(1,1)]):
    E1=msub(R,A1)
    for C,pc in roundm(B1,t,allB):
     F1=msub(C,B1)
     w=div(C[1][0],R[1][1])
     for q2,p2 in sr(w,t):
      D2=zeros(2,1);D2[1][0]=mul(R[1][1],sub(q2,w))
      v=sub(C[0][0],mul(R[0][1],q2))
      for qrhs,phr in sr(v,t):
       D1=zeros(2,1);D1[0][0]=sub(qrhs,v)
       w1=div(qrhs,R[0][0])
       for q1,p1 in sr(w1,t):
        D0=zeros(2,1);D0[0][0]=mul(R[0][0],sub(q1,w1))
        DC=madd(D2,madd(D1,D0));X=[[q1],[q2]];assert matmul(R,X)==madd(C,DC)
        E=madd(E0,matmul(Ti,E1));G=madd(F0,matmul(Ti,madd(F1,DC)))
        assert matmul(madd(A,E),X)==madd(B,G)
        evar=fn(E0)+fn(matmul(Ti,E1));gvar=fn(F0)+sum(fn(matmul(Ti,Q)) for Q in (F1,D2,D1,D0))
        yield pa*pb*pr*pc*p2*phr*p1, E,G,X,evar,gvar,(T,E0,F0,E1,F1,DC)
# Explicit finite W law, independently literal positive harmonic matrix.
def rinv(A):
 n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)]for i,row in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  d=B[i][i];B[i]=[v/d for v in B[i]]
  for j in range(n):
   if j!=i:
    d=B[j][i]
    if d:B[j]=[x-d*y for x,y in zip(B[j],B[i])]
 return [row[n:]for row in B]
def zpow(w,d):
 L=[one]
 for _ in range(d):L.append(mul(L[-1],w))
 return L
d=4;L=2*d+1;rad=64;eta=F(1,2)
U=[z(round(rad*cos(2*pi*h/L)),round(rad*sin(2*pi*h/L)))for h in range(L)]
P=[zpow(w,d)for w in U]
Arows=[[1]*L];rhs=[F(1)]
for k in range(1,d+1):
 Arows.extend([[v[k][0]for v in P],[v[k][1]for v in P]])
 rhs.extend([F(0) if k==1 else -(1-eta)/eta,F(0)])
V=rinv(Arows);w=[sum(a*b for a,b in zip(row,rhs))for row in V];assert min(w)>0 and sum(w)==1
W=[one]+U;ww=[1-eta]+[eta*x for x in w]
assert ssum(sc(v,p)for v,p in zip(W,ww))==z(1-eta)
for k in range(2,d+1):assert ssum(sc(zpow(v,d)[k],p)for v,p in zip(W,ww))==zero
paths=0;frozen_checks=0;nonlinear_bias=0;variance_checks=0;moment_cells=0
for case in range(2):
 A=[[z(F(5,16)+t/F(3)),z(F(1,8))],[z(F(3,16)+t/F(5)),z(F(9+case,16))]]
 B=[[z(F(1,4))],[z(F(-1,8))]]
 if case==1:A=A[::-1];B=B[::-1]
 Ai=inv(A);X0=matmul(Ai,B)
 ME=zeros(2,2);MG=zeros(2,1);MX=zeros(2,1);MM=[zeros(2,1)for _ in range(d+1)]
 se=sf=ve=vf=prob=F(0)
 for index, (p,E,G,X,varE,varG,record) in enumerate(make_trajectory(A,B)):
  assert p>0
  paths+=1;prob+=p
  ME=madd(ME,msc(E,p));MG=madd(MG,msc(G,p));MX=madd(MX,msc(X,p))
  se+=p*fn(E);sf+=p*fn(G);ve+=p*varE;vf+=p*varG
  C1=matmul(Ai,msub(G,matmul(E,X0)));Cs=[X0,C1]
  L1=matmul(Ai,E)
  for k in range(2,d+1):Cs.append(msc(matmul(L1,Cs[-1]),-1))
  for k in range(d+1):MM[k]=madd(MM[k],msc(Cs[k],p))
  if index<18:
   T,E0,F0,E1,F1,DC=record;Ti=inv(T)
   for Wc in [one,U[1],U[3],zero]:
    # Frozen replay is DENSE, including its nonzero now-unannihilated bottom left entry.
    M0=madd(A,mmul(E0,Wc));C0=madd(B,mmul(F0,Wc))
    M=madd(matmul(T,M0),mmul(E1,Wc));C=madd(madd(matmul(T,C0),mmul(F1,Wc)),mmul(DC,Wc))
    assert matmul(Ti,M)==madd(A,mmul(E,Wc)) and matmul(Ti,C)==madd(B,mmul(G,Wc))
    # Add two independent representative secondary dyadic error arrays at differing frames.
    H0=[[z(t/8,t/16),zero],[zero,z(-t/16,t/8)]]
    H1=[[zero,z(t/32,-t/8)],[z(t/16),zero]]
    J0=[[z(t/16,-t/32)],[zero]];J1=[[zero],[z(t/32,t/64)]]
    Ma=madd(madd(matmul(T,madd(M0,H0)),mmul(E1,Wc)),H1)
    Ca=madd(madd(madd(matmul(T,madd(C0,J0)),mmul(F1,Wc)),mmul(DC,Wc)),J1)
    EA=madd(E,zeros(2,2));Esec=madd(H0,matmul(Ti,H1));Fsec=madd(J0,matmul(Ti,J1))
    assert matmul(Ti,Ma)==madd(madd(A,mmul(EA,Wc)),Esec)
    assert matmul(Ti,Ca)==madd(madd(B,mmul(G,Wc)),Fsec)
    frozen_checks+=1
 assert prob==1 and ME==zeros(2,2) and MG==zeros(2,1) and MM[1]==zeros(2,1)
 assert se==ve and sf==vf;variance_checks+=2
 nonlinear_bias+=int(MX!=X0)
 # Literally evaluate the weighted finite Taylor law at every actual W after averaging shadow coefficients.
 total=zeros(2,1)
 for w,p in zip(W,ww):
  powers=zpow(w,d);V0=zeros(2,1)
  for k in range(d+1):V0=madd(V0,mmul(MM[k],powers[k]));moment_cells+=2
  total=madd(total,msc(V0,p))
 assert total==X0
assert nonlinear_bias>0
print(json.dumps(dict(shadow_paths=paths,nonlinear_biased_shadow_fixtures=nonlinear_bias,exact_backward_variance_checks=variance_checks,complex_dense_replay_checks=frozen_checks,finite_multiplier_moment_cells=moment_cells),sort_keys=True,indent=2))
