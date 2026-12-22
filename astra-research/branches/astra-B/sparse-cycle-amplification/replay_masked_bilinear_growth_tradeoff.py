#!/usr/bin/env python3
"""Exact coefficient tests and rational radical bounds for rank/growth tradeoff."""
from fractions import Fraction as F
from itertools import product
from collections import Counter
from math import isqrt
from pathlib import Path
import random,json
S=Counter();rng=random.Random(144889)

def matvec(M,x):return [sum(a*b for a,b in zip(row,x)) for row in M]
def norm2(v):return sum(x*x for x in v)
def identity(A,E,w,omega=None):
 return {(i*w+l,j*w+l,e):1 if omega is None else omega[e] for e,(i,j) in enumerate(E) for l in range(w)}
def factors_equations(D):
 co=Counter()
 for a,b,c in D:
  for i,j,e in product(range(len(a)),range(len(b)),range(len(c))):
   if a[i] and b[j] and c[e]:co[i,j,e]+=a[i]*b[j]*c[e]
 return {key:v for key,v in co.items() if v}
def atom(v):
 z=norm2(v[0])*norm2(v[1])*norm2(v[2]);return F(z)
def sq_bounds(z,K=10**14):
 x=isqrt((z.numerator*K*K)//z.denominator)
 return F(x,K),F(x+1,K)
def growth(D):
 x=[sq_bounds(atom(v)) for v in D];return tuple(map(sum,zip(*x)))

def basis(i,n):return [int(j==i) for j in range(n)]
E=list(product(range(2),repeat=2));w=2
# Standard Strassen on row-major numerical matrices.
A=[[1,0,0,1],[0,0,1,1],[1,0,0,0],[0,0,0,1],[1,1,0,0],[-1,0,1,0],[0,1,0,-1]]
B=[[1,0,0,1],[1,0,0,0],[0,1,0,-1],[-1,0,1,0],[0,0,0,1],[1,1,0,0],[0,0,1,1]]
C=[[1,0,0,1],[0,0,1,-1],[0,1,0,1],[1,0,1,0],[-1,1,0,0],[0,0,0,1],[1,0,0,0]]
# Convert right matrix to vertex-column, then lane-row array.
B=[[a[0],a[2],a[1],a[3]] for a in B]
D=list(zip(A,B,C));T=identity(A,E,w)
assert factors_equations(D)==T
sl,su=growth(D);assert sl**2 >= 65;S['exact_Strassen_coefficients']=64
for omega in ([1,-2,3,4],[F(1,11),3,F(-1,5),-2]):
 D0=[(a,b,[u*v for u,v in zip(c,omega)]) for a,b,c in D]
 assert factors_equations(D0)==identity(A,E,w,omega)
 n0=2*sum(map(abs,omega));tail=min(map(abs,omega))
 sl0,su0=growth(D0);assert sl0**2>=n0*n0+tail*tail;S['weighted_Struth']=S['weighted_Struth']+1
DD=[(a,b,c.copy()) for a,b,c in D];DD[0][2][0]+=F(1,20)
T1=factors_equations(DD);keys=set(T1)|set(T);err2=sum((T1.get(k,0)-T.get(k,0))**2 for k in keys)
assert err2==F(1,100)
eps=F(1,10);uu=sq_bounds(F(8))[0];rhs=(8-uu*eps)**2+(1-eps)**2
assert growth(DD)[0]**2>rhs;S['approx_coefficients']=64
# An alternate nuclear-minimal factorization uses a common orthogonal lane rotation.
rot=((F(3,5),F(4,5)),(F(-4,5),F(3,5)))
for es in [[(0,0)],[(0,1),(1,0),(1,1)],E]:
 Dec=[]
 for e,(a,b) in enumerate(es):
  for lane in rot:
   av=basis(-1,4);bv=basis(-1,4);av[2*a:2*a+2]=lane;bv[2*b:2*b+2]=lane
   Dec.append((av,bv,basis(e,len(es))))
 assert factors_equations(Dec)==identity(A,es,2)
 assert all(atom(g)==1 for g in Dec)
 S['nuclear_optimal_rotated_instances']+=1

# Independent per-gate exact check: chosen top left lane SVD is known because
# U = rational-orthogonal P times diag(s0,...), padded; project its other lanes.
for _ in range(400):
 nL=rng.randrange(2,5);nR=rng.randrange(2,5);w=rng.randrange(2,5);u=min(nL,w)
 s0=sorted([rng.randrange(1,9) for j in range(u)],reverse=True)
 X=[[F(int(i==j)*(s0[j] if j<u else 0)) for j in range(w)] for i in range(nL)]
 # Rotate two physical rows; right lane singular directions stay coordinate axes.
 X[0],X[1]=[F(3,5)*a+F(4,5)*b for a,b in zip(X[0],X[1])],[F(-4,5)*a+F(3,5)*b for a,b in zip(X[0],X[1])]
 Y=[[rng.randrange(-5,6) for i in range(w)] for j in range(nR)]
 F0=[p for p in product(range(nL),range(nR)) if rng.randrange(3)]
 if not F0:continue
 Z=[rng.randrange(-5,6) for p in F0];U2=sum(norm2(v) for v in X);V2=sum(norm2(v) for v in Y);C2=norm2(Z)
 score=sum(z*sum(x*y for x,y in zip(X[i],Y[j])) for z,(i,j) in zip(Z,F0))
 lam2=U2*V2*C2
 assert score**2<=s0[0]**2*V2*C2<=lam2
 # Exact reshaped residual Frobenius from expanded outer product.
 residual=[0]+[1]*(w-1)
 actual=sum((Z[e]*X[i][l]*Y[j][r]*residual[l])**2 for e,l,f,r in product(range(len(F0)),range(w),range(len(F0)),range(w)) for i,j in [F0[f]])
 bound=C2*sum(sum(x*x for x in X[i][1:])*norm2(Y[j]) for i,j in F0)
 assert actual==bound<=lam2-score**2
 S['exact_gate_reshape_and_tail_tests']+=1
out={**S,'unweighted_strassen_growth_interval':[float(sl),float(su)],'benchmark_exact_nuclear_minimum':8,'intrinsic_squared_lower_R7':65}
Path(__file__).with_name('MASKED-BILINEAR-RANK-FROBENIUS-GROWTH-REPLAY.json').write_text(json.dumps(out,indent=2)+'\n');print(out)
