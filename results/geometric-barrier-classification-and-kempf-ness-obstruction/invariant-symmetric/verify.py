#!/usr/bin/env python3
from fractions import Fraction as Q
import itertools,random,json
rng=random.Random(23122516)
out={k:0 for k in ("weyl_orbit_covariance","weyl_support_radius","cartan_root_pair","radial_root_gradient","cartan_gram_derivative","even_root_derivative","root_mode_zero_diagonal")}
def chk(k,e):
    assert e,k
    out[k]+=1
def r():return Q(rng.randint(-6,6),rng.randint(1,11))
def zeros(n):return [[Q(0) for _ in range(n)] for _ in range(n)]
def diag(d):return [[d[i] if i==j else Q(0) for j in range(len(d))] for i in range(len(d))]
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def mul(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def scale(A,t):return [[t*a for a in row] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def comm(A,B):return sub(mul(A,B),mul(B,A))
def dot(A,B):return sum(a*b for u,v in zip(A,B) for a,b in zip(u,v))
def transpose(A):return list(map(list,zip(*A)))
for n in range(2,7):
  for _ in range(14):
    d=[r() for j in range(n)]; mean=sum(d)/n; d=[x-mean for x in d]
    v=[r() for j in range(n)]; mean=sum(v)/n; v=[x-mean for x in v]
    perms=list(itertools.permutations(d)); N=len(perms)
    nr=sum(x*x for x in d);nv=sum(x*x for x in v)
    mu=[sum(w[i] for w in perms)/N for i in range(n)]
    cov=[[sum(w[i]*w[j] for w in perms)/N for j in range(n)] for i in range(n)]
    chk("weyl_orbit_covariance",all(x==0 for x in mu) and all(cov[i][j]==(nr/n if i==j else -nr/(n*(n-1))) for i in range(n) for j in range(n)))
    vals=[sum(a*b for a,b in zip(w,v)) for w in perms]
    m=max(vals); M=-min(vals)
    chk("weyl_support_radius",m>=0 and M>=0 and m*m*(n-1)**2>=nr*nv)

for _ in range(300):
    n=4; d=[r() for j in range(n)]; D=diag(d); G=diag([r() for j in range(n)])
    i,j=rng.sample(range(n),2)
    U=zeros(n);K=zeros(n);U[i][j]=U[j][i]=Q(1);K[i][j]=1;K[j][i]=-1
    alpha=d[i]-d[j]
    chk("cartan_root_pair",comm(D,U)==scale(K,alpha) and comm(D,K)==scale(U,alpha))
    # p projection of root commutator along alpha dual
    chk("radial_root_gradient",dot(G,comm(K,U))==(G[i][i]-G[j][j])*dot(U,U))
    # exponents exp(2x)=q>0 rational => coth(x)=(q+1)/(q-1).
    q=Q(rng.randint(2,20),rng.randint(1,20))
    if q!=1:
        ct=(q+1)/(q-1)
        chk("cartan_gram_derivative",(1-1/q)*ct==1+1/q)
    # even polynomial s(t)=1+c2 t²+c4 t⁴ root ad differential on matrices.
    c2,c4=r(),r()
    W=zeros(n);V=zeros(n)
    for i in range(n):
      for j in range(i,n):
        W[i][j]=W[j][i]=r();V[i][j]=V[j][i]=r()
    X=comm(D,V); DX=comm(W,V)
    Y=comm(D,X); DY=add(comm(W,X),comm(D,DX))
    Z=comm(D,Y); DZ=add(comm(W,Y),comm(D,DY))
    direct=add(scale(DY,c2),scale(add(comm(W,Z),comm(D,DZ)),c4))
    # decomposition by exact g_alpha matrix units, includes alpha=0
    C=zeros(n)
    def dd(a,b):return c2*(a+b)+c4*(a+b)*(a*a+b*b)
    for i in range(n):
      for j in range(n):
        for k in range(n):
          C[i][j]+=dd(d[i]-d[j],d[k]-d[j])*W[i][k]*V[k][j]-dd(d[i]-d[j],d[i]-d[k])*V[i][k]*W[k][j]
    chk("even_root_derivative",C==direct and C==transpose(C))
    rootdiag=[sum(2*dd(0,d[k]-d[i])*W[i][k]*V[i][k] for k in range(n)) for i in range(n)]
    chk("root_mode_zero_diagonal",sum(rootdiag)==0 and rootdiag==[C[i][i] for i in range(n)])
print(json.dumps(out,sort_keys=True,indent=2))

