#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import random,json
rng=random.Random(631241)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,t):return tuple(x*t for x in a)
def sub(a,b):return add(a,sc(b,-1))
def mat(A,B,d):
 return tuple(sum(A[i*d+k]*B[k*d+j] for k in range(d)) for i in range(d) for j in range(d))
def outer(a):return tuple(x*y for x in a for y in a)
def tr(a,d):return sum(a[i*d+i] for i in range(d))
def quad(a,B,d):return sum(a[i]*B[i*d+j]*a[j] for i in range(d) for j in range(d))
def psd(A,d):
 A=[list(A[i*d:(i+1)*d]) for i in range(d)]
 for i in range(d):
  if A[i][i]<0:return False
  if A[i][i]==0:
   if any(A[j][i] for j in range(i+1,d)):return False
   continue
  for j in range(i+1,d):
   for k in range(i+1,d):A[j][k]-=A[j][i]*A[i][k]/A[i][i]
 return True
def avg(bank):
 D=len(bank[0]);s=(F(0),)*D
 for x in bank:s=add(s,x)
 return sc(s,F(1,len(bank)))
matcases=0;quadtests=0;clipcases=0;draws=0
for d in (2,3):
 for _ in range(4):
  B=[[F(rng.randrange(-2,3)) for j in range(2)] for i in range(d)]
  S=[]
  for s in product((-1,1),repeat=2):
   S.append(outer([sum(x*y for x,y in zip(row,s)) for row in B]))
  X=[sc(add(S[i],S[j]),F(1,2)) for i,j in product(range(4),repeat=2)]
  C=avg(X);T=tr(C,d)
  v=avg([mat(sub(z,C),sub(z,C),d) for z in X])
  tx=avg([sc(z,tr(z,d)) for z in X])
  assert psd(sub(sc(C,T),v),d) and psd(sub(sc(C,2*T),tx),d)
  assert psd(sub(sc(C,2*T),avg([mat(z,z,d) for z in X])),d)
  for x,y in product(product((-1,0,1),repeat=d),repeat=2):
   var=sum(sum(x[i]*sub(z,C)[i*d+j]*y[j] for i in range(d) for j in range(d))**2 for z in X)/len(X)
   assert var<=quad(x,C,d)*quad(y,C,d);quadtests+=1
  for tau in (F(1),T/2 if T else F(1),2*T if T else F(1)):
   Y=[sc(z,min(F(1),tau/tr(z,d))) if tr(z,d) else z for z in X]
   assert all(tr(y,d)<=tau for y in Y)
   bias=sub(C,avg(Y));assert psd(bias,d) and psd(sub(sc(tx,1/tau),bias),d)
   EYY=avg([mat(z,z,d) for z in Y])
   assert psd(sub(avg([mat(z,z,d) for z in X]),EYY),d)
   clipcases+=1
  draws+=len(X);matcases+=1
fdcases=0;fdshrinks=0
for D in range(2,9):
 for b in range(1,D+1):
  a=[F(0)]*D;u=[F(0)]*D;lost=F(0)
  for _ in range(100):
   i=rng.randrange(D);v=F(rng.randrange(1,8),rng.randrange(1,5));a[i]+=v;u[i]+=v
   if sum(x>0 for x in u)>=min(2*b,D) and b<D:
    theta=sorted(u,reverse=True)[b-1]
    new=[max(F(0),x-theta) if x>=theta else F(0) for x in u]
    assert max(x-y for x,y in zip(u,new))<=theta
    assert sum(u)-sum(new)>=b*theta
    u=new;lost+=theta;fdshrinks+=1
   assert all(0<=x-y<=lost for x,y in zip(a,u))
   assert lost*b<=sum(a)-sum(u)
  assert max(x-y for x,y in zip(a,u))<=sum(a)/b
  fdcases+=1
stopcases=0;accepted=0
for ee in (F(1,128),F(1,16),F(1,4),F(1,2)):
 for q in (F(i,16) for i in range(0,81)):
  mu=q*q;lam=F(1)
  for k,v in product((F(i,4) for i in range(5)),repeat=2):
   x=(ee*q*k/64)**2;d=ee*mu*v/16
   bound=ee/8+ee*q*k/32+11*x/ee+d
   if abs(mu-lam)<=bound:
    assert abs(mu-lam)<=ee and F(1,2)<mu<2
    assert bound<=ee;accepted+=1
   stopcases+=1
# Halting comparison with safe rational upper on sqrt(1/32768)<1/128.
haltcases=0
for ee in (F(1,512),F(1,64),F(1,8),F(1,2)):
 for rho in [F(i,3) for i in range(3,240)]:
  for R in [rho,2*rho]:
   x=2*rho*ee**2/(65536*R)
   d=4*rho*ee/(256*R)
   assert x<=ee**2/32768 and d<=ee/64
   err=ee/8+ee/64+11*ee/32768+d
   assert err<ee/4
   nu=(1-err)/2
   assert x<=ee**2*nu/4096 and d<=ee*nu/16
   haltcases+=1
print(json.dumps(dict(psd_matrix_cases=matcases,independent_draws=draws,polarization_tests=quadtests,trace_clipping_tests=clipcases,fd_stream_cases=fdcases,fd_shrink_steps=fdshrinks,stop_exact_profiles=stopcases,accepted_profiles=accepted,halt_exact_profiles=haltcases),sort_keys=True,indent=2))
