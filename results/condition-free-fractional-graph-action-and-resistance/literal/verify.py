import json,random
from fractions import Fraction as F
from math import isqrt
from collections import Counter
C=Counter();r=random.Random(1437)
def P(k):return F(2**k) if k>=0 else F(1,2**(-k))
def I(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def mm(a,b):return [[sum(x*y for x,y in zip(s,t)) for t in zip(*b)] for s in a]
def tr(a):return list(map(list,zip(*a)))
def add(a,b):return [[x+y for x,y in zip(s,t)] for s,t in zip(a,b)]
def sc(a,v):return [[x*v for x in s] for s in a]
def sub(a,b):return add(a,sc(b,-1))
def inv(a):
 n=len(a);b=[list(map(F,s))+I(n)[i] for i,s in enumerate(a)]
 for i in range(n):
  p=next(j for j in range(i,n) if b[j][i]);b[p],b[i]=b[i],b[p];z=b[i][i];b[i]=[x/z for x in b[i]]
  for j in range(n):
   if j!=i:z=b[j][i];b[j]=[x-z*y for x,y in zip(b[j],b[i])]
 return [s[n:] for s in b]
def psd(a):
 b=[s[:] for s in a];n=len(b)
 for i in range(n):
  z=b[i][i]
  if z<0:return False
  if z==0:
   if any(b[i][j] for j in range(i+1,n)):return False
   continue
  for j in range(i+1,n):
   for k in range(i+1,n):b[j][k]-=b[j][i]*b[i][k]/z
 return True
def lap(n,e):
 a=[[F(0) for _ in range(n)] for _ in range(n)]
 for i,j,w in e:
  if i<n:a[i][i]+=w
  if j<n:a[j][j]+=w
  if i<n and j<n:a[i][j]-=w;a[j][i]-=w
 return a
def q(a,x):return sum(x[i]*a[i][j]*x[j] for i in range(len(x)) for j in range(len(x)))
for n in range(3,8):
 for it in range(20):
  edges=[(i,j,P(r.randrange(-12,13))) for i in range(n+1) for j in range(i+1,n+1) if r.random()<.35]; L=lap(n,edges);t=P(r.randrange(-2,3));p=F(16); hi=t*p;lo=t/p
  d=lap(n,[e for e in edges if e[2]>=lo]);g=[{i} for i in range(n+1)]
  for i,j,w in edges:
   if w>hi:
    s=g[i]|g[j]
    for k in s:g[k]=s
  labs=sorted({min(g[i]) for i in range(n) if n not in g[i]});k=len(labs);pos={a:i for i,a in enumerate(labs)}
  if not k:continue
  lab=[k if n in g[i] else pos[min(g[i])] for i in range(n+1)];M=[[F(sum(lab[j]==i for j in range(n))) if i==h else F(0) for h in range(k)] for i in range(k)]
  E=[[F(lab[j]==i) for j in range(n)] for i in range(k)];Pi=mm(mm(tr(E),inv(M)),E);V=sub(I(n),Pi);lc=lap(k,[(lab[i],lab[j],w) for i,j,w in edges if lo<=w<=hi and lab[i]!=lab[j]])
  G=inv(add(L,sc(I(n),t)));GD=inv(add(d,sc(I(n),t)));GC=inv(add(lc,sc(M,t)));F0=sub(I(n),sc(G,t));FD=sub(I(n),sc(GD,t));FH=sub(I(n),sc(mm(mm(tr(E),GC),E),t));K=sub(M,sc(mm(mm(M,GC),M),t));A=mm(inv(M),E)
  assert FH==add(V,mm(mm(tr(A),K),A));assert psd(sub(F0,FD)) and psd(sub(FH,FD)) and psd(K) and psd(sub(M,K));C['exact_shifted_identities']+=1
  assert psd(sub(sc(L,F((n+1)**2,t*p)),V));assert psd(sub(sc(L,F(16*(len(edges)+1)*(n+1)**2,t)),FH));C['variational_bounds']+=2
  if FH!=FD:C['nonzero_high_contraction']+=1
  if F0!=FD:C['nonzero_weak_deletion']+=1
  for it2 in range(5):
   x=[F(r.randrange(-4,5)) for _ in range(n)];rep=[x[next(j for j in range(n) if lab[j]==i)] for i in range(k)];mean=[sum(A[i][j]*x[j] for j in range(n)) for i in range(k)];er=q(K,[a-b for a,b in zip(rep,mean)]);v=q(V,x)
   assert er<=n*v and q(FH,x)==v+q(K,mean);C['representative_error_checks']+=1
for d in range(2,9):
 for it in range(20):
  w=[F(r.randrange(1,100),r.randrange(1,8)) for _ in range(d)];s=sum(w)
  for i in range(d):
   for j in range(i+1,d):
    hm=w[i]*w[j]/(w[i]+w[j]);expect=d*(w[i]/s/F(d)+w[j]/s/F(d))*hm;assert expect==w[i]*w[j]/s;C['exact_clique_sample_expectations']+=1
    a=F(999,1000);b=F(1001,1000);x=w[i]*a;y=w[j]*b;assert a*hm<=x*y/(x+y)<=b*hm;C['positive_harmonic_guards']+=1
# Literal positive scalar quadrature alpha=1/2, rational sqrt and Machin pi brackets.
def sqrtlo(x):z=isqrt((x.numerator<<96)//x.denominator);y=F(z,2**48);assert y*y<=x<(y+P(-48))**2;return y
def atan(x):return sum(((-1)**j*x**(2*j+1)/F(2*j+1) for j in range(20)),F(0))
pi=16*atan(F(1,5))-4*atan(F(1,239))
for l in (F(1),F(4),F(16)):
 v=F(0)
 for k in range(-18,18):
  c=P(k)
  for j in range(16):
   t=c*(1+F(j,16));u=t+c/16;mu=2*(sqrtlo(u)-sqrtlo(t))/pi;v+=mu*l/(l+t)
 assert abs(v-sqrtlo(l))<sqrtlo(l)/15;C['known_fractional_quadratures']+=1
assert C['nonzero_high_contraction']>0 and C['nonzero_weak_deletion']>0
print(json.dumps(dict(sorted(C.items())),sort_keys=True,indent=2))
