#!/usr/bin/env python3
"""Signed canonical oriented 8-term macro triangle and its shared heads."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-ternary'))
from triple_scan import T,A
from sympy import Matrix
from itertools import product, permutations,combinations

def fixture(orientation=0):
 G0=[0,2,4,7,8,10,13,14]
 G1=sorted(set(range(16))-set(G0))
 G=[G0,G1][orientation]
 labels=list(product(range(2),range(2),A))
 V=[Matrix([T[t][a]for t in G]).T for a in range(3)]
 R=[M.nullspace()[0]for M in V]
 assert all(len(M.nullspace())==1 for M in V)
 assert all(u in(-1,1)for k in R for u in k)
 assert len({R[0][j]*R[1][j]*R[2][j]for j in range(8)})==1
 V=[M*Matrix.diag(*u)for M,u in zip(V,R)]
 H=[]
 edges=list(zip((0,1,2),((1,2,0)if orientation==0 else (2,0,1))))
 for i,j in edges:
  Hd=[]
  for a,M in enumerate(V):
   N=M.extract([k for k,(_,_,u)in enumerate(labels)if set(u)!={i,j}],range(8))
   L=[w for w in N.nullspace()if any(M*w)]
   assert len(L)>=1 and Matrix.hstack(*(M*x for x in L)).rank()==1,(G,i,j,a, len(L))
   x=L[0]
   assert all(x[k]in(-1,0,1)for k in range(8))
   s=next(v for v in x if v)
   assert all(v in(0,s)for v in x)
   assert sum(v!=0 for v in x)==4
   Hd.append(x*s)
  H.append(Hd)
 W=[Matrix(7,8, lambda i,j: (int(i==j) if j<7 else -1))]*3
 head=[[(W[a]*x) for a,x in enumerate(z)]for z in H]
 return G,V,R,head,H,edges

if __name__=='__main__':
 for o in (0,1):
  G,V,R,head,H,edges=fixture(o)
  print('orientation',o,'edges',edges)
  for e,L in zip(edges,H):
   print(e,[[G[k]for k in range(8) if q[k]]for q in L])
  for a in range(3):
   print('head rank',a,Matrix.hstack(*(L[a] for L in head)).rank())
