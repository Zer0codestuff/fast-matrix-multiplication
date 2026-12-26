#!/usr/bin/env python3
from fractions import Fraction as F
import random,json,itertools,math
rng=random.Random(9261652);counts={}
def ck(k,b,n=1):assert b,k;counts[k]=counts.get(k,0)+n
def mat(n,m,fn):return [[F(fn(i,j))for j in range(m)]for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in T(B)]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,a):return [[a*x for x in row]for row in A]
def sub(A,B):return add(A,scale(B,-1))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(row,x)for row in A]
def normF2(X):return sum(x*x for row in X for x in row)
def seq(X,m,second=False):
    p=[eye(len(X)),scale(X,2 if second else 1)]
    for _ in range(2,m+1):p.append(sub(scale(mul(X,p[-1]),2),p[-2]))
    return p[:m+1]
def det(A):
    if not A:return 1
    H=[r[:]for r in A];a=F(1);n=len(H)
    for i in range(n):
      p=next((j for j in range(i,n)if H[j][i]),None)
      if p is None:return 0
      if p!=i:H[p],H[i]=H[i],H[p];a=-a
      x=H[i][i];a*=x
      for j in range(i+1,n):
       t=H[j][i]/x
       for k in range(i+1,n):H[j][k]-=t*H[i][k]
       H[j][i]=0
    return a
def psd(X):return all(det([[X[i][j]for j in I]for i in I])>=0 for r in range(1,len(X)+1)for I in itertools.combinations(range(len(X)),r))
for n in (2,3,4):
 for rep in range(5):
    H0=mat(n,n,lambda i,j:F(rng.randrange(-4,5),10)if i==j else 0);J0=mat(n,n,lambda i,j:F(rng.randrange(-4,5),10)if i==j else 0)
    Q=mat(n,n,lambda i,j:F(rng.randrange(-2,3),100));R=mat(n,n,lambda i,j:F(rng.randrange(-2,3),100));H=add(H0,add(Q,T(Q)));J=add(J0,add(R,T(R)))
    for X,Y in ((H,H0),(J,J0)):
      ck('contraction',psd(sub(eye(n),X))and psd(add(eye(n),X)))
      m=8;p,q=seq(X,m),seq(Y,m);U=seq(X,m,True);E=sub(X,Y)
      for j in range(1,m+1):
        x=mul(U[j-1],E)
        for l in range(2,j+1):x=add(x,scale(mul(U[j-l],mul(E,q[l-1])),2))
        actual=sub(p[j],q[j]);ck('exact_noncommuting_forcing',actual==x,n*n)
        ck('Cheby_operator_bound',psd(sub(scale(eye(n),j**4*normF2(E)),mul(T(actual),actual))))
    m=5;a,b,c,d=seq(H,m),seq(J,m),seq(H0,m),seq(J0,m)
    h2=max(normF2(sub(H,H0)),normF2(sub(J,J0)))
    for g0 in itertools.product((-1,1),repeat=n):
      g=list(map(F,g0))
      for i in range(m+1):
        for j in range(m+1):
          diff=(dot(mv(a[i],g),mv(b[j],g))-dot(mv(c[i],g),mv(d[j],g)))/n
          ck('actual_cross_moment_bound',diff*diff<=(i*i+j*j)**2*h2)
for M in (2,8,32,128,512):
 for n in (1,9,1000,10**6):
  e=F(1,M);C=64;cost=0;var=F(0);t=1
  while t<=M:
    x=F(C*C*M,t)/(n*n*e**4);s=math.isqrt(x.numerator//x.denominator)
    if s*s<x:s+=1
    s=max(1,s);ck('dyadic_sample_ceiling',s*s>=x and (s==1 or (s-1)**2<x))
    var+=F(1,n*s);cost+=t*s;t*=2
  ck('dyadic_band_noise_sum',var<=4*e*e/C)
  ck('dyadic_band_cost',cost<=2*M+4*C*M/(n*e*e))
def scalar(x,m):
    p=[F(1),x]
    for j in range(2,m+1):p.append(2*x*p[-1]-p[-2])
    return p
m=4;grid=list(itertools.product([F(-1),F(-1,2),F(0),F(1,2),F(1)],repeat=2));idx=[(i,j)for i in range(m+1)for j in range(m+1)if i+j]
W=[F(1,i*i+j*j)for i,j in idx];M=[[scalar(x,m)[i]*scalar(y,m)[j]for x,y in grid]for i,j in idx];Wsum=sum(W)
for rep in range(3):
 p0=[F(rng.randrange(1,5))for _ in grid];s=sum(p0);p0=[x/s for x in p0];target=mv(M,p0);p=[F(0)for _ in grid];p[0]=1
 for t in range(50):
    err=[a-b for a,b in zip(mv(M,p),target)];val=sum(w*a*a for a,w in zip(err,W));ck('actual_FW_gap',val<=16*Wsum/(t+1))
    grad=mv(T(M),[2*w*a for w,a in zip(W,err)]);j=min(range(len(grid)),key=lambda i:grad[i]);v=[-x for x in p];v[j]+=1
    change=mv(M,v);ck('simplex_curvature_exact',sum(w*a*a for w,a in zip(W,change))<=4*Wsum)
    s=F(2,t+2);p=[a+s*b for a,b in zip(p,v)];ck('actual_FW_probability',sum(p)==1 and min(p)>=0)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
