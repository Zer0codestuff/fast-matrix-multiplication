"""Symbolic conic discriminant and exact projective prime-power obstructions."""
from pathlib import Path
from math import gcd
from fractions import Fraction as F
from itertools import product
import json
import sympy as s
l,j=s.symbols('l j')
r=2*l*(l-(l-4)*j)/((l-4)*j*j+3*l);Y=l+j*r;t=r-l+1
Z=((l-1)*t+1)/(l-4);u=t*(t-1+Y)/(2*Z);h=u-l+1
Q=((l-4)*j*j-l)*((l**3-10*l*l+29*l-20)*j*j-8*l*(l-4)*j-l**3-2*l*l+27*l)
D=l*(j*l-4*j-l)**2*Q/((l-4)*(j*l-2*j+l)**2*((l-4)*j*j+3*l)**2)
assert s.factor((h-t)**2+4*u*u/((l-4)*t)-D)==0
assert s.factor(t**3-h*t*t+(u+(l-1)*u*u/(l-4))*t+u*u/(l-4))==0
def quart(w,a,b):
 return w*(w-4)*((w-4)*a*a-w*b*b)*((w**3-10*w*w+29*w-20)*a*a-8*w*(w-4)*a*b-(w**3+2*w*w-27*w)*b*b)
def archive(w):
 T=[];n=2*w
 E=[[F(int(i==j))for j in range(n)]for i in range(n)]
 A=[sum(row[j]for row in E[:w])for j in range(n)]
 B=[sum(row[j]for row in E[w:])for j in range(n)]
 for i in range(w):
  T.extend([(w,[E[i][j]+B[j]/w for j in range(n)]),(w,[E[w+i][j]+A[j]/w for j in range(n)]),(-1,[E[i][j]+E[w+i][j]for j in range(n)])])
 T.append((-F(1,w),[a+b for a,b in zip(A,B)]));assert len(T)==3*w+1
 U={(a,a,a):w-1 for a in range(n)}
 for i,k in product(range(w),repeat=2):
  if i==k:continue
  for P in ((i,i,k+w),(i,k+w,k+w)):
   for z in range(3):U[P[z:]+P[:z]]=1
 for a,b,c in product(range(n),repeat=3):
  assert sum(p*q[a]*q[b]*q[c]for p,q in T)==U.get((a,b,c),0)
 return [(str(p),list(map(str,q)))for p,q in T]
out=[]
for w,p,e in ((6,2,8),(7,7,4),(9,5,4),(10,2,8),(11,7,4),(13,13,4)):
 C=[]
 for k in range(1,e+1):
  m=p**k;T={v*v%m for v in range(m)}
  X=[a for a in range(m)if quart(w,a,1)%m in T]
  Y=[b for b in range(0,m,p)if quart(w,1,b)%m in T]
  C.append([len(X),len(Y)])
 assert C[-1]==[0,0]
 H=dict(l=w,prime=p,first_zero_exponent=e,chart_counts=C)
 if w in (7,9,10):H.update(products=3*w+1,coeff_checks=(2*w)**3,terms=archive(w))
 out.append(H);print(w,p,e,C,flush=True)
Path('B-E35-CROWN-UNWEIGHTED-PROJECTIVE-LOCAL-OBSTRUCTIONS.json').write_text(json.dumps(dict(homogeneous_quartic='l(l-4)*[(l-4)a^2-l b^2]*[(l^3-10l^2+29l-20)a^2-8l(l-4)ab-(l^3+2l^2-27l)b^2]',charts=out),indent=2)+'\n')
