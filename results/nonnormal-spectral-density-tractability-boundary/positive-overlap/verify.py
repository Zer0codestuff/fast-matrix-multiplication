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
def diag(v):return mat(len(v),len(v),lambda i,j:v[i] if i==j else 0)
def tr(A):return sum(A[i][i] for i in range(len(A)))
def rot(n,i,j,c,s):
 Q=eye(n);Q[i][i]=Q[j][j]=c;Q[j][i]=s;Q[i][j]=-s;return Q
def orth(n):
 Q=eye(n)
 for _ in range(3):
  i,j=rng.sample(range(n),2);a,b=rng.choice(((3,4),(5,12),(8,15)));d=math.isqrt(a*a+b*b)
  Q=mul(Q,rot(n,i,j,F(a,d),F(b,d)))
 ck('literal_orthogonality',mul(T(Q),Q)==eye(n),n*n);return Q
def scalar(v,m):return [X[0][0] for X in seq([[v]],m)]
for n in (2,3,4,5):
 for rep in range(6):
  U,V=orth(n),orth(n);hv=[F(rng.randrange(-4,5),5)for _ in range(n)];jv=[F(rng.randrange(-4,5),5)for _ in range(n)]
  H=mul(U,mul(diag(hv),T(U)));J=mul(V,mul(diag(jv),T(V)));O=mul(T(U),V);P=mat(n,n,lambda i,j:O[i][j]**2/n)
  ck('positive_probability',min(x for r in P for x in r)>=0 and sum(map(sum,P))==1)
  ck('both_marginals',all(sum(r)==F(1,n)for r in P)and all(sum(r)==F(1,n)for r in T(P)),2*n)
  m=5;a,b=seq(H,m),seq(J,m);ah,bj=[scalar(x,m)for x in hv],[scalar(x,m)for x in jv]
  for k in range(m+1):
   for l in range(m+1):
    X=mul(a[k],b[l]);target=sum(P[i][j]*ah[i][k]*bj[j][l]for i in range(n)for j in range(n));ck('actual_mixed_trace',target==tr(X)/n)
    vals=[dot(g,mv(X,g))/n for g in itertools.product((-1,1),repeat=n)];ex=sum(vals)/len(vals);ck('exact_sign_mean',ex==target)
    var=sum((x-ex)**2 for x in vals)/len(vals);ck('exact_sign_variance',var<=F(2,n))
  # arbitrary nonlinear 1-Lipschitz slices, first in each coordinate
  def f(x,y):return abs(x-y/2)/2+(x+y)/4
  target=sum(P[i][j]*f(hv[i],jv[j])for i in range(n)for j in range(n));first=second=F(0)
  for s in range(n):
   vs=[V[i][s]for i in range(n)];Fj=mul(U,mul(diag([f(x,jv[s])for x in hv]),T(U)));first+=dot(vs,mv(Fj,vs))/n
  for i in range(n):
   ui=[U[j][i]for j in range(n)];Fi=mul(V,mul(diag([f(hv[i],y)for y in jv]),T(V)));second+=dot(ui,mv(Fi,ui))/n
  ck('arbitrary_two_slice_forms',target==first==second,2)
  # commuting degeneration incl tied h-values
  Jc=mul(U,mul(diag(jv),T(U)));bc=seq(Jc,m)
  for k in range(m+1):
   for l in range(m+1):ck('commuting_joint_law',tr(mul(a[k],bc[l]))/n==sum(ah[i][k]*bj[i][l]for i in range(n))/n)
  # Polar sign transport with complex diagonal labels represented by two rational coordinates.
  Q,W=orth(n),orth(n);rv=[F(rng.randrange(1,8),4)for _ in range(n)];R=mul(W,mul(diag(rv),T(W)));X=mul(Q,R)
  Z=mat(n,n,lambda i,j:Q[i][j]**2);ck('polar_transport_bistochastic',all(sum(r)==1 for r in Z)and all(sum(r)==1 for r in T(Z)),2*n)
  cost=F(0);bound=F(0)
  for _ in range(2):
   lv=[F(rng.randrange(-9,10),7)for _ in range(n)];mv0=[F(rng.randrange(-9,10),7)for _ in range(n)];L,M=diag(lv),diag(mv0)
   CQ=sub(mul(L,Q),mul(Q,M));CX=sub(mul(L,X),mul(X,M));ck('literal_polar_cost',normF2(CQ)==sum(Z[i][j]*(lv[i]-mv0[j])**2 for i in range(n)for j in range(n)))
   ck('opposite_complex_coordinate_blocks',normF2(CQ)==normF2(sub(mul(M,T(Q)),mul(T(Q),L))))
   cost+=normF2(CQ);bound+=normF2(CX)/min(rv)**2
  ck('conditioned_polar_sign_bound',cost<=bound)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
