#!/usr/bin/env python3
"""Independent full symbolic F2(a,b,theta) verification (64 coefficients)."""
import json
from itertools import product
zero=frozenset()
one=frozenset([(0,0,0)])
def mul(x,y):
 z=set()
 for p,q in product(x,y):
  s=tuple(i+j for i,j in zip(p,q))
  if s in z:z.remove(s)
  else:z.add(s)
 return frozenset(z)
class F:
 def __init__(self,x=0,d=one):
  self.x=one if x==1 else zero if x==0 else frozenset(x);self.d=d
 def __ops(self,y):
  return y if isinstance(y,F) else F(y)
 def __add__(self,y):
  y=self.__ops(y)
  return F(mul(self.x,y.d)^mul(y.x,self.d),mul(self.d,y.d))
 __radd__=__add__
 def __mul__(self,y):
  y=self.__ops(y)
  return F(mul(self.x,y.x),mul(self.d,y.d))
 __rmul__=__mul__
 def __truediv__(self,y):
  assert y.x
  return F(mul(self.x,y.d),mul(self.d,y.x))
 def __eq__(self,y):
  y=self.__ops(y);return mul(self.x,y.d)==mul(y.x,self.d)
a,b,t=[F([tuple(int(i==j) for i in range(3))])for j in range(3)]
A=[tuple(F(int(i==j)) for i in range(4))for j in range(4)]
e,i,j,k=A
def add(x,y):return tuple(p+q for p,q in zip(x,y))
def sc(d,x):return tuple(d*y for y in x)
def ext(u,v):
 x,y=u;z,w=v
 return (x*z+a*y*w,x*w+y*z+y*w)
def sig(u):return (u[0]+u[1],u[1])
def qm(x,y):
 p,q=x[:2],x[2:];r,s=y[:2],y[2:]
 return (*add(ext(p,r),sc(b,ext(q,sig(s)))),*add(ext(p,s),ext(q,sig(r))))
U=[e,i,j,k];V=[e,add(i,e),j,k]
w=(t,F(1),F(1),t/a);w1=add(w,e)
ds=[t,1+t,a]
P=[w]+[add(u,sc(d,w1)) for d,u in zip(ds,U[1:])]
Q=[w1]+[add(v,sc(d,w)) for d,v in zip(ds,V[1:])]
L=[[1,t,1+t,a],[1,a/(1+t),a/t,a],[1,a/t,b/(1+t),b],[1,1+t,b*t/a,b]]
R=[[1,1,1,1],[t,a/(1+t),a/t,1+t],[1+t,a/t,b/(1+t),b*t/a],[a,a,b,b]]
# Catch table mistakes with the independent crossed-product multiplication.
for i,j in product(range(4),repeat=2):
 direct=qm(U[i],V[j])
 replay=add(sc(L[i][j],P[i]),sc(R[i][j],Q[j]))
 assert direct==replay,(i,j)
print(json.dumps({'base':'F2(a,b,theta)','products':8,'checked_coordinates':64,'result':'PASS'},indent=2))
