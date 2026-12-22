from itertools import permutations
from fractions import Fraction as F
def clean(a):
 while a and not a[-1]:a.pop()
 return a
def add(a,b):
 c=[0]*max(len(a),len(b))
 for i,x in enumerate(a):c[i]+=x
 for i,x in enumerate(b):c[i]+=x
 return clean(c)
def mul(a,b):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]+=x*y
 return clean(c)
def scale(a,c):return [x*c for x in a]
def det(A):
 d=[]
 for P in permutations(range(len(A))):
  i=sum(P[j]>P[k] for j in range(len(P)) for k in range(j+1,len(P)))
  z=[(-1)**i]
  for j in range(len(P)):z=mul(z,A[j][P[j]])
  d=add(d,z)
 return d
P=[1,4,1];Q=[1,2,1,2];R=[2,2,2,2];S=add(P,Q)
a=scale(R,-1);b=scale(S,-1);c=[];d=P
g=[0,1,0,1];h=[-2,-1,0,1];i=[-1,-2]
M=[[a,b,c,d,[]],[[],a,b,c,d],[g,h,i,[],[]],[[],g,h,i,[]],[[],[],g,h,i]]
D=det(M)
print('resultant',D)
def div(a,b):
 a=list(map(F,a));b=list(map(F,b)); out=[F(0)]*max(0,(len(a)-len(b)+1))
 while a and len(a)>=len(b):
  j=len(a)-len(b);q=a[-1]/b[-1];out[j]=q
  for k,x in enumerate(b):a[k+j]-=x*q
  clean(a)
 return out,a
def vv(x,p):
 if not x:return 10000
 v=0
 while x%p==0:x//=p;v+=1
 return v
for p in (2,3,5,7,11,13,17,19,23,29,31):
 print(p,[vv(x,p) for x in D])
print('roots u=-2,-1,0,1,2')
for u in (-2,-1,0,1,2):print(u,sum(x*u**j for j,x in enumerate(D)))
print(div(D,[1,4,1]))
from math import isqrt
def mod(a,b,p):
 a=[x%p for x in a];clean(a);b=[x%p for x in b];clean(b)
 z=pow(b[-1],-1,p)
 while a and len(a)>=len(b):
  j=len(a)-len(b);q=a[-1]*z%p
  for i,t in enumerate(b):a[i+j]=(a[i+j]-q*t)%p
  clean(a)
 return a
def expmod(a,n,b,p):
 r=[1]
 while n:
  if n&1:r=mod(mul(r,a),b,p)
  n>>=1
  if n:a=mod(mul(a,a),b,p)
 return r
def gcd(a,b,p):
 while b:a,b=b,mod(a,b,p)
 return scale(a,pow(a[-1],-1,p)) if a else []
for p in range(2,1000):
 if any(p%q==0 for q in range(2,isqrt(p)+1)):continue
 h=[0,1]
 for _ in range(13):h=expmod(h,p,D,p)
 g0=expmod([0,1],p,D,p)
 cond=(h==[0,1],len(gcd(D,add(g0,[0,-1]),p))==1)
 if cond==(True,True):
  print('irreducible prime',p);break
print('modular factor degrees')
for p in (2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103):
 if len(gcd(D,[(i+1)*x for i,x in enumerate(D[1:])],p))!=1:continue
 h=[0,1];deg=[]
 for k in range(1,14):
  h=expmod(h,p,D,p);g=add(h,[0,-1]);n=len(gcd(D,g,p))-1
  n-=sum(t for t in deg if k%t==0)
  assert n%k==0,(p,k,n,deg)
  deg.extend([k]*(n//k))
 print(p,deg)
for a in range(-400,401):
 for b in (-12,-6,-4,-3,-2,-1,1,2,3,4,6,12):
  q,r=div(D,[b,a,1])
  if not r: print('factor',a,b,q)
