#!/usr/bin/env python3
from fractions import Fraction as F
from math import sin,cos,pi,isqrt
from itertools import product
from functools import lru_cache
import random,json
zero=(F(0),F(0));one=(F(1),F(0))
def z(x,y=0):return (F(x),F(y))
def add(a,b):return (a[0]+b[0],a[1]+b[1])
def sub(a,b):return (a[0]-b[0],a[1]-b[1])
def sc(a,t):return (a[0]*t,a[1]*t)
def mul(a,b):return (a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0])
def conj(a):return (a[0],-a[1])
def norm(a):return a[0]**2+a[1]**2
def div(a,b):return sc(mul(a,conj(b)),1/norm(b))
def zpowers(a,d):
 A=[one]
 for k in range(d):A.append(mul(A[-1],a))
 return A
def inverse(A):
 n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  c=B[i][i];B[i]=[x/c for x in B[i]]
  for j in range(n):
   if j!=i:
    c=B[j][i]
    if c:B[j]=[x-c*y for x,y in zip(B[j],B[i])]
 return [row[n:] for row in B]
def psd(A):
 A=[r[:] for r in A];n=len(A)
 for i in range(n):
  if A[i][i]<0:return False
  if A[i][i]==0:
   if any(A[j][i] for j in range(i+1,n)):return False
   continue
  for j in range(i+1,n):
   for k in range(i+1,n):
    A[j][k]-=A[j][i]*A[i][k]/A[i][i]
 return True
def pow2ceil(x):
 r=1
 while r<x:r*=2
 return r
@lru_cache(None)
def tables(d,R):
 L=2*d+1
 U=[z(round(R*cos(2*pi*j/L)),round(R*sin(2*pi*j/L))) for j in range(L)]
 assert len(set(U))==L
 P=[zpowers(x,d) for x in U]
 A=[[1]*L]
 for k in range(1,d+1):
  A.append([p[k][0] for p in P]);A.append([p[k][1] for p in P])
 return U,inverse(A)
def nearest(x):return int((x+F(1,2))//1)
def quant(x,Delta,d,R):
 U,B=tables(d,R)
 c=z(nearest(x[0]/Delta),nearest(x[1]/Delta));f=sub(sc(x,1/Delta),c)
 assert all(abs(q)<=F(1,2) for q in f)
 p=zpowers(f,d);rhs=[F(1)]
 for k in range(1,d+1):rhs.extend(p[k])
 w=[sum(a*b for a,b in zip(row,rhs)) for row in B]
 assert sum(w)==1 and min(w)>0
 vals=[sc(add(c,u),Delta) for u in U]
 y=[sc(sub(q,x),1/(R*Delta)) for q in vals]
 return vals,w,y
def relative(x,u,d,R0):
 assert norm(x)>0
 t=u*u*norm(x);Delta=F(1)
 while t<(R0*Delta)**2:Delta/=2
 while t>=(2*R0*Delta)**2:Delta*=2
 t0=t/Delta**2;R=isqrt(t0.numerator//t0.denominator)
 assert R0<=R<2*R0 and F(R*R)<=t0<F((R+1)**2)
 vals,w,_=quant(x,Delta,d,R)
 y=[div(sub(q,x),sc(x,u)) for q in vals]
 return vals,w,y,R
def expectation(w,v):
 t=zero
 for p,q in zip(w,v):t=add(t,sc(q,p))
 return t
def check_mom(w,y,d,eta):
 P=[zpowers(x,d) for x in y];G=[]
 for i in range(1,d+1):assert expectation(w,[p[i] for p in P])==zero
 for i in range(d+1):
  G.append([expectation(w,[mul(p[i],conj(p[j])) for p in P]) for j in range(d+1)])
 n=d+1;M=[[F(0)]*(2*n) for _ in range(2*n)]
 for i,j in product(range(n),repeat=2):
  a,b=G[i][j];M[i][j]=a;M[i+n][j+n]=a;M[i][j+n]=-b;M[i+n][j]=b
 lo=[[M[i][j]-(1-eta if i==j else 0) for j in range(2*n)] for i in range(2*n)]
 hi=[[(1+eta if i==j else 0)-M[i][j] for j in range(2*n)] for i in range(2*n)]
 assert psd(lo) and psd(hi)
 return n*n
mom_cases=0;mom_entries=0;nodal_count=0
for d in (1,2,4,8,12):
 eta=F(1,8);R0=pow2ceil(64*(2*d+1)*d/eta)
 for x in [z(0),z(F(-7,17),F(2,7)),z(F(1,2),F(-1,2)),z(F(19,5),F(28,11))]:
  vals,w,y=quant(x,F(1,16),d,R0)
  assert all(abs(len(w)*q-1)<=eta/8 for q in w)
  mom_entries+=check_mom(w,y,d,eta/2);mom_cases+=1;nodal_count+=len(w)
  if norm(x):
   vals,w,y,R=relative(x,F(1,64),d,R0)
   mom_entries+=check_mom(w,y,d,eta);mom_cases+=1;nodal_count+=len(w)
# Independent ideal coefficient calculation on two primitive variables.
def padd(a,b):
 c=dict(a)
 for k,x in b.items():c[k]=c.get(k,F(0))+x
 return {k:x for k,x in c.items() if x}
def pmul(a,b):
 c={}
 for (i,j),x in a.items():
  for (k,l),y in b.items():
   t=(i+k,j+l);c[t]=c.get(t,F(0))+x*y
 return {k:x for k,x in c.items() if x}
def psc(a,x):return {k:y*x for k,y in a.items() if y*x}
def pref(x,t,rel):
 X={(0,0):x,(1,0):t*x if rel else t}
 Y=padd(pmul(X,X),psc(X,2))
 if rel:Y=pmul(Y,{(0,0):F(1),(0,1):t})
 else:Y=padd(Y,{(0,1):t})
 P=padd(pmul(Y,X),Y)
 truth=P[(0,0)];error={k:v for k,v in P.items() if k!=(0,0)}
 D=max(sum(k) for k in error)
 return truth,sum(v*v for v in error.values()),D
dagcases=0;dagrows=0;ratios=[]
d=8;eta=F(1,32);R0=pow2ceil(64*(2*d+1)*d/eta)
# Use one each to ensure exact adaptive relative table costs remain tractable.
for rel,x,t in [(False,F(5,7),F(1,16)),(True,F(-3,4),F(1,16))]:
 truth,ideal,D=pref(x,t,rel)
 assert 2*D<=d
 if rel:X,p,_yy,_=relative(z(x),t,d,R0)
 else:X,p,_yy=quant(z(x),t/R0,d,R0)
 mean=zero;v=F(0);vreal=F(0);sq=zero;psum=F(0)
 for a,p0 in zip(X,p):
  y0=add(mul(a,a),sc(a,2))
  if rel:Y,q,xi,R=relative(y0,t,d,R0)
  else:Y,q,xi=quant(y0,t/R0,d,R0)
  # conditional higher moments exactly for every downstream adaptive center.
  T=[zpowers(v,d) for v in xi]
  assert all(expectation(q,[v[k] for v in T])==zero for k in range(1,d+1))
  for b,p1 in zip(Y,q):
   out=add(mul(b,a),b);err=sub(out,z(truth))
   pp=p0*p1;psum+=pp;mean=add(mean,sc(out,pp))
   v+=pp*norm(err);vreal+=pp*err[0]**2;sq=add(sq,sc(mul(err,err),pp));dagrows+=1
 assert psum==1 and mean==z(truth) and sq==zero and 2*vreal==v
 assert (1-eta)**D*ideal<=v<=(1+eta)**D*ideal
 ratios.append(float(v/ideal));dagcases+=1
# Exact interval-independent Fourier perturbation constant inequalities.
constants=0
for d in range(1,100):
 for eta in (F(1,4),F(1,16),F(1,64)):
  L=2*d+1;R=pow2ceil(64*L*d/eta)
  assert 8*L*d/R<=eta/8 and 2*d/R<=eta/32
  assert (1-eta/8)*(1-eta/16)**2>=1-eta/2
  assert (1+eta/8)*(1+eta/16)**2<=1+eta/2
  assert (1-eta/2)*(1-2*F(d,R))>=1-eta
  constants+=1
# Report only exact check counts, not rounded quantitative performance.
print(json.dumps(dict(moment_cases=mom_cases,exact_complex_gram_entries=mom_entries,actual_grid_nodes=nodal_count,full_adaptive_dag_laws=dagcases,enumerated_adaptive_outcomes=dagrows,constant_ledgers=constants,node_tables=len(tables.cache_info().__str__()) if False else tables.cache_info().currsize),sort_keys=True,indent=2))
