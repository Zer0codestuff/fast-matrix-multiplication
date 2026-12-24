#!/usr/bin/env python3
from fractions import Fraction as F
from math import sin,cos,pi,comb
from itertools import product
from functools import lru_cache
import random,json
zero=(F(0),F(0));one=(F(1),F(0))
def z(x=0,y=0):return F(x),F(y)
def add(a,b):return a[0]+b[0],a[1]+b[1]
def sub(a,b):return a[0]-b[0],a[1]-b[1]
def sc(a,t):return a[0]*t,a[1]*t
def mul(a,b):return a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]
def norm(a):return a[0]**2+a[1]**2
def powers(a,d):
 P=[one]
 for i in range(d):P.append(mul(P[-1],a))
 return P
def esum(w,v):
 t=zero
 for p,q in zip(w,v):t=add(t,sc(q,p))
 return t
def rinv(A):
 n=len(A);B=[list(map(F,row))+[F(i==j) for j in range(n)] for i,row in enumerate(A)]
 for i in range(n):
  j=next(j for j in range(i,n) if B[j][i]);B[i],B[j]=B[j],B[i]
  c=B[i][i];B[i]=[x/c for x in B[i]]
  for j in range(n):
   if j!=i:
    c=B[j][i]
    if c:B[j]=[x-c*y for x,y in zip(B[j],B[i])]
 return [row[n:] for row in B]
def mm(A,B):return [[sum(a*b for a,b in zip(row,col))for col in zip(*B)]for row in A]
def msub(A,B):return [[a-b for a,b in zip(aa,bb)]for aa,bb in zip(A,B)]
def eye(n):return [[F(i==j)for j in range(n)]for i in range(n)]
def diagscale(A,c):return [[c*x for x in row]for row in A]
def en(A):return max(abs(x)for row in A for x in row)
def fn(A):return sum(x*x for row in A for x in row)
def floorpow2(v):
 r=F(1)
 while r>v:r/=2
 while 2*r<=v:r*=2
 return r
def pow2ceil(v):
 r=1
 while r<v:r*=2
 return r
def ceillog(v):
 r=F(1);k=0
 while r<v:r*=2;k+=1
 return k
def nearest(x):return int((x+F(1,2))//1)
def mround(A,h):return [[h*nearest(x/h)for x in row]for row in A]
oracle_calls=0;newton_checks=0
def approximate(A,B,K,p):
 global oracle_calls,newton_checks
 oracle_calls+=1
 n=len(A);m=len(B[0]);eps=F(1,2**p)
 h=floorpow2(eps/(1024*(n+m)*K*K))
 AA=mround(A,h);BB=mround(B,h);PP=diagscale(list(map(list,zip(*AA))),F(1,4))
 L=ceillog(64*K*K*(p+ceillog(K)+10));dd=floorpow2(min(h/4,eps/(1024*K*n*2**L)))
 I=eye(n)
 for k in range(L):
  R=msub(diagscale(I,2),mm(AA,PP));PP=mround(mm(PP,R),dd)
  assert en(PP)<=4*K
 R=msub(I,mm(AA,PP));assert fn(R)<= (eps/F(64)/K)**2
 X=mm(PP,BB);T=mm(rinv(A),B)
 assert fn(msub(X,T))<=eps*eps
 newton_checks+=1;return X
def radius(j):return (F(1,4096),F(1,256),F(1,16))[j] if j<3 else 1-F(1,2**(j-2))
def degree(j):return (2,4,8)[j] if j<3 else 2**j*(2**(j+1)-1+j+6)
def tail(j):return F(1,2**(2**j-1))
def mass(j):return tail(j)-tail(j+1)
def radint(j):
 d=degree(j);L=2*d+1
 return pow2ceil(max(512*L*d,8/(radius(j+1)-radius(j))))
def delta(t,j):return t*radius(j)/radint(j)
@lru_cache(None)
def table(j):
 d=degree(j);L=2*d+1;R=radint(j)
 U=[z(round(R*cos(2*pi*h/L)),round(R*sin(2*pi*h/L))) for h in range(L)]
 P=[powers(x,d) for x in U];A=[[1]*L]
 for k in range(1,d+1):A.extend([[q[k][0] for q in P],[q[k][1] for q in P]])
 return U,rinv(A)
moment_checks=0
def weights(x,t,J,centers,check=False):
 global moment_checks
 vals=[];errs=[];ws=[];result=None
 for j in range(J+1):
  d=degree(j);r=radius(j);R=radint(j);L=2*d+1;U,inv=table(j);D=delta(t,j)
  c=centers[j];f=sub(sc(z(x),1/D),z(c))
  assert norm(f)<1
  prev=[powers(e,d) for e in errs];b=[one]
  for k in range(1,d+1):b.append(sc(esum(ws,[P[k]for P in prev]),-1/(mass(j)*r**k)))
  fp=powers(f,d);rhs=[F(1)]
  for k in range(1,d+1):rhs.extend(esum([F(comb(k,l)*R**l)for l in range(k+1)],[mul(fp[k-l],b[l])for l in range(k+1)]))
  w=[sum(a*b for a,b in zip(row,rhs))for row in inv]
  assert sum(w)==1 and min(w)>0
  vv=[sc(add(z(c),u),D)for u in U];e=[sc(sub(q,z(x)),1/t)for q in vv]
  assert max(map(norm,e))<1
  vals.extend(vv);errs.extend(e);ws.extend(mass(j)*p for p in w)
  if check:
   pp=[powers(q,d)for q in errs]
   for k in range(1,d+1):assert esum(ws,[q[k]for q in pp])==zero;moment_checks+=1
  result=vv,w
 return result
def cumulative(w):
 C=[F(0)]
 for p in w:C.append(C[-1]+p)
 return C
def floor(x):return x.numerator//x.denominator
def decision(C,U):return next(i for i in range(len(C)-1) if C[i]<=U<C[i+1])
rng=random.Random(89021)
samples=0;ambiguities=0;sensitivity=0;chart_checks=0;inverse_cases=0;sr_cases=0;mm_reductions=0
for n,p,case in [(2,1,0),(2,2,1),(3,3,2),(4,2,3)]:
 A=[[F(i==j,2)+F(rng.randint(-1,1),64*n+1) for j in range(n)]for i in range(n)]
 # introduce row interchange so initial direct factorization would need selection
 rng.shuffle(A)
 B=[[F(i==j)for j in range(p)]for i in range(n)]
 K=F(4);true=mm(rinv(A),B)
 for b in (6,13,22):approximate(A,B,K,b)
 beta=F(1,16);t=floorpow2(beta/(4*(n+p)));levels={(i,j):(i+j+case)%3 for i,j in product(range(n),range(p))}
 J=max(levels.values());dm=min(delta(t,j)for j in range(J+1));Dsum=sum(degree(j)for j in range(J+1));Lmax=max(2*degree(j)+1 for j in range(J+1))
 cache={}
 def oracle(b):
  if b not in cache:cache[b]=approximate(A,B,K,b)
  return cache[b]
 centers={}
 for i,j in levels:
  centers[i,j]=[]
  for l in range(levels[i,j]+1):
   dl=delta(t,l);bl=ceillog(16/dl);a=oracle(bl)[i][j]
   c=nearest(a/dl);centers[i,j].append(c)
   assert abs(true[i][j]/dl-c)<=F(9,16)
   chart_checks+=1
 b0=ceillog(128*Dsum*Dsum/dm);q=ceillog(128*n*p*(Lmax+1))
 W={};vals={};truthC={};selected={};U={}
 for i,j in levels:
  x=true[i][j];l=levels[i,j];cc=centers[i,j]
  v,w=weights(x,t,l,cc,True);vals[i,j]=v;truthC[i,j]=cumulative(w)
  # Near-threshold uniforms for selected coordinates force multiple certified refinements.
  if (i+j)%3==0:U[i,j]=truthC[i,j][1]+F(1,2**(q+7))
  else:U[i,j]=F(rng.randrange(1,2**80),2**80+1)
  if U[i,j]>=1:U[i,j]=F(1,3)
  assert U[i,j] not in truthC[i,j]
 for s in range(32):
  if len(selected)==len(levels):break
  xp=oracle(b0+q+s);den=2**(q+s);rad=F(1,8*den)
  for i,j in levels:
   if (i,j) in selected:continue
   x=true[i][j];l=levels[i,j];cc=centers[i,j]
   v,w=weights(xp[i][j],t,l,cc);C=cumulative(w);T=truthC[i,j]
   assert v==vals[i,j] and max(abs(a-b)for a,b in zip(C,T))<=rad
   sensitivity+=len(C)
   lo=F(floor(den*U[i,j]),den);hi=lo+F(1,den)
   dchosen=None
   for k in range(len(C)-1):
    if lo>C[k]+(rad if k else 0) and hi<C[k+1]-(rad if k+1<len(C)-1 else 0):dchosen=k;break
   if dchosen is None:ambiguities+=1
   else:
    assert dchosen==decision(T,U[i,j]);selected[i,j]=v[dchosen];samples+=1
 assert len(selected)==len(levels)
 RR=[[selected[i,j][0]for j in range(p)]for i in range(n)]
 assert fn(msub(mm(A,RR),B))<=beta*beta
 if p==n:
  assert fn(msub(rinv(RR),A))<=beta*beta;inverse_cases+=1
# Exact scalar adjacent SR decisions at a grid point and arbitrarily near midpoint/uniform threshold.
for x in [F(1,2),F(3,8),F(3,8)+F(1,2**70),F(-1,7)]:
 D=F(1,4)
 for u in [F(1,2)+F(1,2**50+1),F(1,5),F(7,11)]:
  truth=floor(x/D+u)
  for b in range(1,100):
   eps=F(1,2**b);a=F(nearest(x/eps))*eps;ul=F(floor(u*2**b),2**b)
   lo=(a-eps)/D+ul;hi=(a+eps)/D+ul+eps
   if floor(lo)==floor(hi):
    assert floor(lo)==truth;sr_cases+=1;break
  else:raise AssertionError("no decision")
# Classic literal block product extraction
for n in (1,2,3):
 U=[[F(rng.randint(-4,4))for j in range(n)]for i in range(n)]
 V=[[F(rng.randint(-4,4))for j in range(n)]for i in range(n)]
 H=eye(3*n)
 for i,j in product(range(n),repeat=2):H[i][n+j]=U[i][j];H[n+i][2*n+j]=V[i][j]
 Hi=rinv(H);assert [row[2*n:]for row in Hi[:n]]==mm(U,V);mm_reductions+=1
assert ambiguities>0 and inverse_cases>0
print(json.dumps(dict(oracle_calls=oracle_calls,newton_checks=newton_checks,chart_checks=chart_checks,exact_prefix_moments=moment_checks,certified_sample_decisions=samples,ambiguous_refinements=ambiguities,threshold_enclosure_checks=sensitivity,stable_inverse_cases=inverse_cases,ordinary_SR_decisions=sr_cases,block_MM_reductions=mm_reductions),sort_keys=True,indent=2))
