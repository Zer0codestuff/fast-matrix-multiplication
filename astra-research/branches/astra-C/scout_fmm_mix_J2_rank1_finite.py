import sympy as S
import numpy as np
from itertools import product
from math import sqrt
o=(-1+1j*sqrt(3))/2
def data(A,e):
 B=(A-1)/(3*A+1);Ap=(A+1)/(1-3*A)
 a=(A-B)/4;ap=(Ap-A)/4
 y=-(B-e*A)/2
 x=-4*(e*ap-a)-3*y
 c=(2*a+1)*(B+e*A)/2-2*x*a
 return x,y,c
def pure(A):
 B=(A-1)/(3*A+1)
 u=(A-B+1j*sqrt(3)*(A+B))/4
 f=A*(A+2*B-1)/2;g=B*(2*A+B+1)/2
 return np.array([u,u.conjugate(),1,f,g],dtype=complex)
def dual(vals,j):
 u,w,v,f,g=vals
 return np.array([o**(-j)*w,o**j*u,v,g,f])
for j in range(3):
 roots=[-1/sqrt(3),1/sqrt(3)] if j!=1 else [-sqrt(5)/3,sqrt(5)/3,(3+sqrt(33))/6,(3-sqrt(33))/6,(-3+sqrt(33))/6,(-3-sqrt(33))/6]
 for A in roots:
  if j==1:
   e=(-81*A**5+81*A**4+207*A**3-189*A**2-90*A+64)/16
   Z=(-27*A**5+69*A**3-26*A)/4
  else:
   e=3*A-2;Z=-A
  x,y,c=data(A,e);lam=x+1j*sqrt(3)*y
  B=np.array([[0,2*o,0,0],[2*o.conjugate(),0,0,0],[lam,lam.conjugate(),c+.5,e],[0,0,1,0]])
  T=np.linalg.solve(B,B.T)
  x0=pure(A)[:4];y0=dual(pure(Z),j)[:4]
  M=np.column_stack([x0,T@x0,y0,np.linalg.solve(T,y0)])
  BB=(M.T@B@M)
  inv=np.linalg.inv(BB)
  m=(inv-inv.T)[:2,2:]
  aa,bb=BB[0,2],BB[0,3]
  defect=m@np.array([aa,bb])-np.array([-1,1])
  print(j,round(A,6),'e',round(e,6),'Z',round(Z,6),'det',np.linalg.det(M),'defect',np.round(defect,12),'BB',np.round(BB.real,7))
