#!/usr/bin/env python3
"""Cubic projected determinant of rank-two paired cutting companion."""
import itertools,json
Z={(0,0,0):1}
P={(1,0,0):1}; Q={(0,1,0):1}; R={(0,0,1):1}
def add(x,y):
 z=x.copy()
 for e,v in y.items():z[e]=z.get(e,0)+v
 return {e:v for e,v in z.items()if v}
def neg(x):return {e:-v for e,v in x.items()}
def mul(x,y):
 z={}
 for e,v in x.items():
  for f,w in y.items():
   g=tuple(a+b for a,b in zip(e,f));z[g]=z.get(g,0)+v*w
 return {e:v for e,v in z.items()if v}
def matrix(A,B,C,D):
 O=[{}, {}, {}]
 a,b,c,d=A,B,C,D
 def w(x):
  A,B,C=x
  return [[neg(B),A,{}],[neg(C),{},A],[{},neg(C),B]]
 def nv(x):return [neg(z)for z in x]
 T=[[list(map(add,a,d)),c,nv(b)],[b,d,O],[nv(c),O,a]]
 return [sum((w(v)[i]for v in row),[])for row in T for i in range(3)]
def determinant(M):
 cache={}
 def f(i,J):
  if not J:return Z
  if (i,J)in cache:return cache[i,J]
  s={}
  for k,j in enumerate(J):
   if M[i][j]:
    a=mul(M[i][j],f(i+1,J[:k]+J[k+1:]))
    s=add(s,neg(a)if k%2 else a)
  cache[i,J]=s
  return s
 return f(0,tuple(range(len(M))))
def rk(A,p):
 A=[r.copy() for r in A];n=0
 for j in range(len(A[0])):
  i=next((i for i in range(n,len(A))if A[i][j]%p),None)
  if i is None:continue
  A[n],A[i]=A[i],A[n];x=pow(A[n][j]%p,-1,p)
  for i in range(n+1,len(A)):
   s=A[i][j]*x%p
   if s:A[i]=[(a-s*b)%p for a,b in zip(A[i],A[n])]
  n+=1
 return n
def ev(M,p,q,r,pr):
 return [[sum(v*pow(p,e[0],pr)*pow(q,e[1],pr)*pow(r,e[2],pr)for e,v in A.items())%pr for A in b]for b in M]
E1=[Z,{},{}];E2=[{},Z,{}];E3=[{},{},Z];O=[{},{},{}]
M=matrix([neg(P),neg(Q),neg(R)],E1,E2,E3)
det=determinant(M)
assert det==mul(add(R,neg(mul(P,Q))),add(Z,R)),det
N={'determinant':'(r-pq)(1+r)','fibers':{}}
for pr in (2,3,7,101):
 count={}
 s=list(range(min(9,pr)))
 for p,q,r in itertools.product(s,repeat=3):
    key=f'{int((r-p*q)%pr==0)}{int((1+r)%pr==0)}'
    z=rk(ev(M,p,q,r,pr),pr)
    count.setdefault(key,{}); count[key][z]=1+count[key].get(z,0)
 # nilpotent center alpha=b, projection basis a,c,d
 J=matrix(E1,O,E2,E3)
 z=rk(ev(J,0,0,0,pr),pr)
 N['fibers'][pr]={'a-normalized':count,'intersection-central-nilpotent-rank':z}
print(json.dumps(N,indent=2))
