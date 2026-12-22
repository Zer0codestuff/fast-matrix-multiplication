from pathlib import Path
from itertools import product
from math import gcd
from random import Random
import json
p=Path(__file__).parent
D=json.loads((p/'scout_F437_fractional_three_packet.json').read_text())
S,T=D['slices']
def det(M):
 return M[0][0]*(M[1][1]*M[2][2]-M[1][2]*M[2][1])-M[0][1]*(M[1][0]*M[2][2]-M[1][2]*M[2][0])+M[0][2]*(M[1][0]*M[2][1]-M[1][1]*M[2][0])
def mat(A,B):
 return [[sum(u*v for u,v in zip(a,b))for b in zip(*B)]for a in A]
def tc(A,B,u,v):
 return [[u*x+v*y for x,y in zip(a,b)]for a,b in zip(A,B)]
def inv(M):
 d=det(M);assert abs(d)==1
 return [[d*(-1)**(i+j)*(M[(j+1)%3][(i+1)%3]*M[(j+2)%3][(i+2)%3]-M[(j+1)%3][(i+2)%3]*M[(j+2)%3][(i+1)%3])*(-1)**(i+j)for j in range(3)]for i in range(3)]
def norm(x):
 g=gcd(*x)
 if not g:return tuple(x),0
 if next(v for v in x if v)<0:g=-g
 return tuple(v//g for v in x),g
E=[[1,0,0],[0,1,0],[0,0,1]]
R=Random(437)
J=[];used=set()
for a,b,c,d in product(range(-4,5),repeat=4):
 if abs(a*d-b*c)!=1:continue
 A=tc(S,T,a,b);B=tc(S,T,c,d)
 if not det(A):continue
 key=tuple(tuple(r)for r in A+B)
 if key in used:continue
 used.add(key)
 z=sum(abs(v)for x in A+B for v in x)
 J.append((z,(a,b,c,d),A,B))
J.sort(key=lambda t:t[0])
def find(X,A,B):
 G=inv(X)
 assert mat(X,G)==E
 V=mat(G,A);W=mat(G,B)
 R0=[]
 for u,v in zip(V,W):
  C={}
  for k in range(-10,11):
   e,w=norm([y-k*x for x,y in zip(u,v)])
   C[e]=(k,w)
  R0.append(C)
 P=set.union(*(set(r)for r in R0))
 for y in P:
  if all(y in b or (0,0,0)in b for b in R0):
   k,e=zip(*(b[y]if y in b else b[(0,0,0)]for b in R0))
   Z=[(list(x),[1,k[i]],V[i]) for i,x in enumerate(zip(*X))]
   if any(y):Z.append(([sum(u*v for u,v in zip(a,e))for a in X],[0,1],list(y)))
   assert len(Z)<=4
   return Z
for h in range(200000):
 U=[r.copy()for r in E]
 for _ in range(R.randrange(0,9)):
  i,j=R.sample(range(3),2)
  u=R.choice((-2,-1,1,2))
  U[i]=[x+u*y for x,y in zip(U[i],U[j])]
 if max(abs(x)for a in U for x in a)>15:continue
 for z,tr,A,B in J[:36]:
  Q0=find(U,A,B)
  if Q0:
   a,b,c,d=tr;dd=a*d-b*c
   Z=[(x,[dd*(d*v[0]-b*v[1]),dd*(-c*v[0]+a*v[1])],y)for x,v,y in Q0]
   assert [sum(t[0][i]*t[1][j]*t[2][k]for t in Z)for i,j,k in product(range(3),range(2),range(3))]==D['tensor']
   print('found',h,Z,flush=True)
   (p/'scout_F437_integer_four_pencil.json').write_text(json.dumps(Z,indent=2)+'\n')
   exit()
print('no feasible four-slot result in fixed search')
