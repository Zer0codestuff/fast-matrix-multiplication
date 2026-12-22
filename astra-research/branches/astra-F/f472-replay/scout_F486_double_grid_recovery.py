"""Exploit each F481 fixed colour's four pairs as a 4x4 grid of 2D blocks."""
from pathlib import Path
p=Path(__file__).parent
P=p/'scout_F485_same_colour_fixed_support_geometry.py'
H=globals().copy();H['__file__']=str(P);exec(compile(P.read_text().split('for g in G:')[0],str(P),'exec'),H)
from fractions import Fraction as Q
from itertools import product
from flint import fmpq as Qf, fmpq_mat as M
import sys
S=H['H'];J0=H['J0'];groups=H['G'];X=H['X'];t0=H['t']
def f(x):return Qf(x.numerator,x.denominator)
def sq(x):return Q(int(x.numerator),int(x.denominator))
def M0(X):return M([[f(x)for x in r]for r in X])
def basis(X):
 if not X:return []
 Z,r=M0(X).rref();return [[sq(Z[i,j])for j in range(Z.ncols())]for i in range(r)]
def orth(X,n):
 R=basis(X);J=[next(j for j,w in enumerate(a)if w)for a in R]
 if not R:return [[Q(int(i==j))for j in range(n)]for i in range(n)]
 return [[Q(int(i==j))-sum(Q(int(i==k))*r[j]for r,k in zip(R,J))for i in range(n)]for j in range(n)if j not in J]
T=S['H']
def frozen(G):
 flags=[{},{}]
 for a,i in G:
  n=X[i][a]
  if a==0:n=T['tp'](n)
  F=tuple(map(tuple,basis([n[j:j+4]for j in range(0,16,4)])))
  flags[a].setdefault(F,[]).append(i)
 return flags
def spaces(F,L):
 V=[]
 for a in range(2):
  W=[]
  for k in F[a]:
   Q0=orth(k,4)
   U=[[sum(Q0[j][q]*L[a][4*q+s if a==0 else 4*s+q][h]for q in range(4))for h in range(8)]for j,s in product(range(2),range(4))]
   B=orth(U,8)
   assert len(B)==2
   W.extend(B)
  V.append(W)
 return V
def flagsrun(t,A):
 L,_=S['maps'](t);V=spaces(A,L)
 rk=[len(basis(v))for v in V]
 print('full coordinate sum ranks:',rk)
 if rk!=[8,8]:return
 W=[list(map(sq,M0(v).transpose().inv().entries()))for v in V]
 B=S['target'](t,T['P0'])
 K={}
 for k in range(8):
  D0=M(8,8,[f(B[64*i+8*j+k])for i,j in product(range(8),repeat=2)])
  K[k]=M(8,8,list(map(f,W[0])))*D0*M(8,8,list(map(f,W[1]))).transpose()
 H0=[[basis([[sq(K[k][2*a+j,2*b+l])for k in range(8)]for j,l in product(range(2),repeat=2)])for b in range(4)]for a in range(4)]
 print('block dims',[[len(w)for w in row]for row in H0])
 R=[orth([x for w in row for x in orth(w,8)],8)for row in H0]
 C0=[orth([x for row in H0 for x in orth(row[b],8)],8)for b in range(4)]
 print('intersection dims',list(map(len,R)),list(map(len,C0)))
 print('known factor projections match?',[[len(basis([X[i][2][q] for q in []]))]for i in []])
 print('pair joins',[[len(basis(R[a]+C0[b]))for b in range(4)]for a in range(4)],flush=True)
 return (R,C0,H0,K)
for g,A in enumerate(map(frozen,groups)):
 print('group',g,A[0].values(),A[1].values(),flush=True)
 for q in [(-1,-1),(-1,13),(13,-1),(3,4),(-1,201)]:
  t=t0[:2]+tuple(map(Q,q))+t0[4:]
  print(q,flush=True)
  flagsrun(t,A)
