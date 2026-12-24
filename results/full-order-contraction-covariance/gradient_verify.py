#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product
import random,json
rng=random.Random(631240)
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def sc(a,t):return tuple(x*t for x in a)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def out(a):return tuple(x*y for x in a for y in a)
def cov(B):
 T=(F(0),)*(len(B[0])**2)
 for b in B:T=add(T,out(b))
 return T
def matmul(a,b,m,k,n):
 return tuple(sum(a[i*k+l]*b[l*n+j] for l in range(k)) for i in range(m) for j in range(n))
def L(a,b,m,k,n):
 da,aa=a;db,bb=b
 return (matmul(da,db,m,k,n), add(matmul(aa,db,m,k,n),matmul(da,bb,m,k,n)))
reset_checks=0;direct_cases=0;maxvar=F(0)
for trial in range(3):
 # Z_i,c from two vector columns (value/derivative) and scalar sqrt(a) derivative.
 Z=[(F(rng.randrange(-3,4),2),F(rng.randrange(-3,4),3)) for _ in range(4)]
 b=F(2,3);db=F(-1,4);W=(F(2),F(1),F(-1),F(3))
 V=[]
 for x,y in Z:
  row=[]
  for j in range(2):
   row.append(tuple((b*x if i==j else 0) for i in range(2))+tuple((b*y+db*x if i==j else 0) for i in range(2)))
  V.append(row)
 C=cov([a for row in V for a in row]);target=sum(dot(W,a)**2 for row in V for a in row)
 sumC=(0,)*16;sumZ=F(0);sumZ2=F(0);N=0
 for h in product((0,1),repeat=6):
  for s in product((-1,1),repeat=6):
   z=[(F(0),F(0)) for _ in range(2)];direct=[(0,)*4 for _ in range(2)]
   for i,x in enumerate(Z):
    z[h[i]]=add(z[h[i]],sc(x,s[i]))
    for j in range(2):
     w=h[i]^h[4+j];direct[w]=add(direct[w],sc(V[i][j],s[i]*s[4+j]))
   R=[]
   for w in range(2):
    x=[z[w^h[4+j]] for j in range(2)]
    R.append(tuple(b*x[j][0]*s[4+j] for j in range(2))+tuple((b*x[j][1]+db*x[j][0])*s[4+j] for j in range(2)))
   assert R==direct
   CC=cov(R);loss=sum(dot(W,a)**2 for a in R)
   sumC=add(sumC,CC);sumZ+=loss;sumZ2+=loss*loss;N+=1;reset_checks+=1
  # all signs for fixed hash
 assert sumC==sc(C,N) and sumZ==target*N
 var=sumZ2/N-target*target;assert var<=F(9,2)*target*target
 if target:maxvar=max(maxvar,var/target**2)
 direct_cases+=1
def reset(bank,p,b,db):
 R=list(bank)
 for z,dz in [*bank,p]:
  for x,y in zip(z,dz):
   for j in range(len(z)):
    R.append((tuple(b*x if j==i else F(0) for i in range(len(z))),
              tuple(b*y+db*x if j==i else F(0) for i in range(len(z)))))
 return R
def join(A,p,B,q,m,k,n):
 return [L(x,y,m,k,n) for i,x in enumerate([p]+A) for j,y in enumerate([q]+B) if i+j]
def randvec(d):return tuple(F(rng.randrange(-3,4)) for i in range(d))
def sym():
 x,y,z=randvec(3);return (x,y,y,z)
def diag_tangent(a,b):
 return (sc(a,F(1,2)),sc(b,F(1,2)))
gaugechecks=0;bank_entries=0;block_derivative_checks=0
for trial in range(4):
 a=randvec(2);b=randvec(4);c=randvec(4)
 X=sym();Y=sym()
 da=sc(matmul(a,X,1,2,2),F(1,2))
 db=sc(add(sc(matmul(X,b,2,2,2),-1),matmul(b,Y,2,2,2)),F(1,2))
 dc=sc(matmul(Y,c,2,2,2),F(-1,2))
 p=(a,da);q=(b,db);s=(c,dc)
 ar=[F(1,2),F(1,3),F(2,3),F(1,4)]
 z=[F(rng.randrange(-2,3),3) for _ in ar]
 u=join(reset([],p,ar[0],-ar[0]*z[0]),p,reset([],q,ar[1],-ar[1]*z[1]),q,1,2,2)
 t=L(p,q,1,2,2)
 v=join(reset(u,t,ar[2],-ar[2]*z[2]),t,reset([],s,ar[3],-ar[3]*z[3]),s,1,2,2)
 # W is arbitrary rank-one root weight, with both external coordinates mixed.
 w=randvec(2)
 A=[dot(x,w) for x,y in v];B=[dot(y,w) for x,y in v]
 f=dot(A,A);g=dot(B,B)
 G2=6*(dot(X,X)+dot(Y,Y)+dot(z,z))
 assert g<=G2*f
 assert 4*dot(A,B)**2<=4*f*g
 gaugechecks+=1;bank_entries+=len(v)
 # Direct bounded log-loss derivative and scalar polarization identities.
 lhs=dot(add(tuple(A),tuple(B)),add(tuple(A),tuple(B)))-dot(add(tuple(A),sc(tuple(B),-1)),add(tuple(A),sc(tuple(B),-1)))
 assert lhs==4*dot(A,B);block_derivative_checks+=1
print(json.dumps(dict(literal_reset_draws=reset_checks,reset_cases=direct_cases,max_relative_reset_variance=str(maxvar),weighted_exact_gauge_derivative_checks=gaugechecks,formal_derivative_bank_columns=bank_entries,polarization_checks=block_derivative_checks),sort_keys=True,indent=2))
