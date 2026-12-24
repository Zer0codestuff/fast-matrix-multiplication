#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
import json, random
rng=random.Random(631241)
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def add(a,b):return tuple(x+y for x,y in zip(a,b))
def scale(a,s):return tuple(s*x for x in a)
def zeros(d):return (0,)*d
def outer(a):return tuple(x*y for x in a for y in a)
def cov(bank):
 C=zeros(len(bank[0])**2)
 for v in bank:C=add(C,outer(v))
 return C
def qform(C,W):return dot(C,W)
def direct(V,ha,hb,sa,sb,r):
 z=[zeros(len(V[0][0])) for _ in range(r)]
 for i in range(len(V)):
  for j in range(len(V[i])):
   w=ha[i]^hb[j];z[w]=add(z[w],scale(V[i][j],sa[i]*sb[j]))
 return z
def walsh(A):
 R=A[:];n=len(R);s=1
 while s<n:
  for i in range(0,n,s*2):
   for j in range(i,i+s):
    a,b=R[j],R[j+s];R[j]=add(a,b);R[j+s]=add(a,scale(b,-1))
  s*=2
 return R
def bucket(A,h,s,r):
 R=[zeros(len(A[0])) for _ in range(r)]
 for i,a in enumerate(A):
  if i:R[h[i]]=add(R[h[i]],scale(a,s[i]))
 return R
def transform(L,a,b,ha,hb,sa,sb,r):
 A=bucket(a,ha,sa,r);B=bucket(b,hb,sb,r)
 X=walsh(A);Y=walsh(B)
 C=[scale(z,F(1,r)) for z in walsh([L(x,y) for x,y in zip(X,Y)])]
 for w in range(r):
  C[w]=add(C[w],scale(L(a[0],B[w^ha[0]]),sa[0]))
  C[w]=add(C[w],scale(L(A[w^hb[0]],b[0]),sb[0]))
 return C
cases=0;all_draws=0;walsh_checks=0;ratios=[]
for m,n,r in [(2,2,2),(2,2,4),(2,3,2),(3,3,2)]:
 for trial in range(3):
  d=2
  if trial!=1:
   # Exact arbitrary bilinear map from tiny input vectors to two outputs.
   a=[tuple(rng.randrange(-3,4) for _ in range(2)) for i in range(m)]
   b=[tuple(rng.randrange(-3,4) for _ in range(2)) for i in range(n)]
   coeff=[[rng.randrange(-2,3) for _ in range(4)] for _ in range(d)]
   def L(x,y):return tuple(dot(row,[i*j for i in x for j in y]) for row in coeff)
   V=[[L(x,y) if i+j else zeros(d) for j,y in enumerate(b)] for i,x in enumerate(a)]
  else:
   # Nonseparable arbitrary vectors: stronger than rank-one bank.
   V=[[tuple(rng.randrange(-4,5) for _ in range(d)) if i+j else zeros(d) for j in range(n)] for i in range(m)]
  W=add(outer((1,-2)),outer((2,1))) if trial==0 else outer((1,2))
  C=cov([v for row in V for v in row]);target=qform(C,W)
  Csum=zeros(d*d);qsum=0;qsq=0;N=0
  for h in product(range(r),repeat=m+n):
   ha=h[:m];hb=h[m:]
   for s in product((-1,1),repeat=m+n):
    sa=s[:m];sb=s[m:]
    D=direct(V,ha,hb,sa,sb,r)
    if trial!=1 and N%13==0:
     assert D==transform(L,a,b,ha,hb,sa,sb,r)
     walsh_checks+=1
    B=cov(D);Csum=add(Csum,B);Q=qform(B,W)
    qsum+=Q;qsq+=Q*Q;N+=1
  assert Csum==scale(C,N) and qsum==target*N
  var=F(qsq,N)-target*target
  assert var>=0 and var<=F(9,r)*target*target
  if target:ratios.append(var* r/(target*target))
  cases+=1;all_draws+=N
# Local covariance bank for scalar factorized relative noise (R(M)=b^2 M).
# r=1 gives a particularly small but nontrivial exact branch law with both stochastic
# children and positive consumed intermediate resets. Each sketch law is enumerated,
# not a sampling benchmark.
def scalarjoin(A,B):
 # A,B lists [mean, factors...]; one bucket (rank=1)
 counter=Counter()
 for s in product((-1,1),repeat=len(A)+len(B)):
  x=sum(s[i]*t for i,t in enumerate(A))
  y=sum(s[len(A)+j]*t for j,t in enumerate(B))
  z=x*y-s[0]*s[len(A)]*A[0]*B[0]
  counter[z]+=1
 D=sum(counter.values());return {z:F(c,D) for z,c in counter.items()}
def exact_root_f(p,q,C,D,a,b):
 X=C+a*a*(C+p*p);Y=D+b*b*(D+q*q)
 return X*q*q+p*p*Y+X*Y
recursive_tests=0;conditional_tests=0;maxratio=F(0)
for k in range(5):
 vals=[F(x) for x in (1+k,2,-1,3)]
 noise=[F(1,2),F(1,4),F(1,2),F(1,4)]
 root_noise=[F(1,2),F(3,4)]
 u=scalarjoin([vals[0],noise[0]*vals[0]],[vals[1],noise[1]*vals[1]])
 v=scalarjoin([vals[2],noise[2]*vals[2]],[vals[3],noise[3]*vals[3]])
 p=vals[0]*vals[1];q=vals[2]*vals[3]
 C=exact_root_f(vals[0],vals[1],0,0,noise[0],noise[1])
 D=exact_root_f(vals[2],vals[3],0,0,noise[2],noise[3])
 assert sum(x*x*s for x,s in u.items())==C and sum(y*y*t for y,t in v.items())==D
 target=exact_root_f(p,q,C,D,*root_noise)
 mean=F(0);second=F(0);M1=F(0);M2=F(0);M1sq=F(0);M2sq=F(0)
 for x,s in u.items():
  g1=exact_root_f(p,q,x*x,D,*root_noise)
  M1+=s*g1;M1sq+=s*g1*g1
  for y,t in v.items():
   A=[p,x,root_noise[0]*x,root_noise[0]*p]
   B=[q,y,root_noise[1]*y,root_noise[1]*q]
   rootlaw=scalarjoin(A,B)
   g2=exact_root_f(p,q,x*x,y*y,*root_noise)
   m=sum(z*z*w for z,w in rootlaw.items());sq=sum(z**4*w for z,w in rootlaw.items())
   assert m==g2 and sq<=10*g2*g2
   conditional_tests+=1
   mean+=s*t*m;second+=s*t*sq
   M2+=s*t*g2;M2sq+=s*t*g2*g2
 assert M1==M2==mean==target and M1sq<=10*target*target and M2sq<=10*M1sq and second<=10*M2sq
 if target:maxratio=max(maxratio,(second-mean*mean)/(mean*mean))
 recursive_tests+=1
# Exact arbitrary independent pairing-norm inequality for all 3 x 3 pairings
pairings=[((0,1),(2,3)),((0,2),(1,3)),((0,3),(1,2))]
pairing_tests=0
for m,n in [(2,3),(3,3),(3,4)]:
 for _ in range(20):
  A=[[rng.randrange(6) for _ in range(n)] for _ in range(m)]
  Q=sum(x*x for a in A for x in a)**2
  def slots(P,i,j):
   z=[None]*4
   for k in P[0]:z[k]=i
   for k in P[1]:z[k]=j
   return z
  for P,T in product(pairings,repeat=2):
   M=0
   for i,k,j,l in product(range(m),range(m),range(n),range(n)):
    x=slots(P,i,k);y=slots(T,j,l)
    s=1
    for p,q in zip(x,y):s*=A[p][q]
    M+=s
   assert M<=Q;pairing_tests+=1
def fmt(x):return str(x.numerator)+"/"+str(x.denominator)
print(json.dumps(dict(local_cases=cases,exact_signed_hash_draws=all_draws,walsh_literal_comparisons=walsh_checks,local_max_scaled_variance=fmt(max(ratios)),recursive_exact_laws=recursive_tests,conditional_root_laws=conditional_tests,recursive_max_variance_ratio=fmt(maxratio),pairing_norm_checks=pairing_tests),sort_keys=True,indent=2))
