#!/usr/bin/env python3
"""Unimodular cyclic-contraction certificates for independently nested Strassen."""
import ast,json,math
from itertools import permutations,product
from pathlib import Path
T=ast.parse(Path('strassen_nested_seed49.py').read_text())
F=ast.literal_eval(next(t.value for t in T.body if isinstance(t,ast.Assign) and [getattr(a,'id',None) for a in t.targets]==['F0']))
def mm(A,B,n):return tuple(sum(A[n*i+k]*B[n*k+j] for k in range(n)) for i,j in product(range(n),repeat=2))
def mul(t,m,n):return mm(mm(t[m],t[(m+1)%3],n),t[(m+2)%3],n)
def det(A):
 return sum((-1)**sum(p[i]>p[j] for i in range(len(p)) for j in range(i+1,len(p)))*math.prod(A[i][p[i]] for i in range(len(A))) for p in permutations(range(len(A))))
J=[(1,2,3,4),(1,2,3,5),(1,2,3,4)];R=[]
for m,idx in enumerate(J):
 rows=[mul(t,m,2) for t in F]
 assert all(rows[j][0]+rows[j][3]==1 for j in range(1,7))
 h=det([rows[j] for j in idx]);assert abs(h)==1;R.append({'mode':m,'indices_0_based':idx,'rows':rows,'basis_det':h})
 print('mode',m,'cyclic product basis',idx,'determinant',h)
# A sample independently chosen integral inner gauge in every leaf, verifying the
# 16x16 span witness directly modulo several primes. The theorem uses the exact
# unit determinants above and does not rely on these finite examples.
def kron(A,B):return tuple(A[2*(i//2)+(j//2)]*B[2*(i%2)+(j%2)] for i,j in product(range(4),repeat=2))
def inv(M):
 a,b,c,d=M;q=a*d-b*c;assert abs(q)==1
 return tuple(q*x for x in (d,-b,-c,a))
def rank(A,p):
 S={}
 for row in A:
  x=[v%p for v in row]
  while any(x):
   j=next(j for j,v in enumerate(x) if v)
   if j not in S:
    q=pow(x[j],-1,p);S[j]=[v*q%p for v in x];break
   x=[(v-x[j]*w)%p for v,w in zip(x,S[j],strict=True)]
 return len(S)
G=[(1,0,0,1),(1,1,0,1),(2,1,1,1),(0,1,-1,0),(1,2,1,3)]
A=[tuple(G[(i*i+3*m+i*m)%len(G)] for m in range(3)) for i in range(7)]
for m,idx in enumerate(J):
 R0=[]
 for i,j in product(idx,repeat=2):
  t=tuple(kron(F[i][h],mm(mm(A[i][h],F[j][h],2),inv(A[i][(h+1)%3]),2)) for h in range(3))
  R0.append(mul(t,m,4))
 assert all(rank(R0,p)==16 for p in (2,3,5,7,101))
 print('sample 16 cyclic products full rank at 2,3,5,7,101, mode',m)
Path('strassen_nested_integral_lattice_rigidity_verify.json').write_text(json.dumps(R,separators=(',',':'))+'\n')
