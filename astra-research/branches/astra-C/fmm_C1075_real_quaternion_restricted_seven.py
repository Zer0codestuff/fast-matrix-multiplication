#!/usr/bin/env python3
"""Seven rational gates for Q × Im(Q) → Q; replay quaternion slices exactly."""
from fractions import Fraction as Q
import json

# Short coordinates A=(s,u3,-u2,u1); output is (-real, i,j,k).
def e(n,i): return [Q(j==i) for j in range(n)]
BC=[]
for j,k,r,s,d,sign in ((0,1,1,Q(1,2),Q(2,3),1),(1,2,3,Q(1,2),Q(2,3),1),(0,2,2,Q(2),Q(-1,6),-1)):
 for eps in (1,-1):
  a=e(4,0);a[0]=d;a[r]=-eps/(2*s)
  b=[q+eps*s*p for q,p in zip(e(3,j),e(3,k))]
  c=[Q(sign)*(1+eps*s)]+[q-eps*s*p for q,p in zip(e(3,j),e(3,k))]
  BC.append((a,b,c))
BC.append(([Q(-5,3),Q(1),Q(-1),Q(1)],[Q(1)]*3,e(4,0)))
def neg(v):return [-x for x in v]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def qm(x,y):
 s,*u=x;t,*v=y
 return [s*t-dot(u,v)]+[s*v[i]+t*u[i]+u[(i+1)%3]*v[(i+2)%3]-u[(i+2)%3]*v[(i+1)%3] for i in range(3)]
def conj(x):return [x[0],*neg(x[1:])]
def original(x,y):
 s,u1,u2,u3=x
 A=(s,u3,-u2,u1)
 z=[sum(dot(a,A)*dot(b,y)*c[i] for a,b,c in BC) for i in range(4)]
 return [-z[0],*z[1:]]
for i in range(4):
 for j in range(3):
  assert original(e(4,i),e(3,j))==qm(e(4,i),[Q(0),*e(3,j)]),(i,j)
# Jain's tau=(I,L_i,L_j), where the left factor q is in span(1,i,j).
k=e(4,3)
for i in range(3):
 for j in range(4):
  x=e(4,i);y=e(4,j); xp=qm(conj(x),k)
  assert xp[0]==0
  z=conj(qm(original(conj(y),xp[1:]),neg(k)))
  assert z==qm(x,y),(i,j,z,qm(x,y))
print(json.dumps({'products':[{'A':[str(x) for x in a],'B':[str(x) for x in b],'C':[str(x) for x in c]} for a,b,c in BC], 'brent_original':48,'brent_Jain':48},indent=2))
