#!/usr/bin/env python3
"""Unimodular elimination for canonical Strassen's central exposure and exact affine parameterization."""
from pathlib import Path
from itertools import product,combinations,permutations
import json
from leaf_exposure import S,outer,tangent
M=[a+[0] for j in range(1,7) for a in tangent(S,j)]+[outer(S[0])+[1]]
D={};P=tuple(range(64))
while M:
 x=next(((i,j) for i,a in enumerate(M) for j in P if abs(a[j])==1),None)
 if x is None:break
 i,j=x;P=tuple(k for k in P if j!=k)
 a=M.pop(i);a=[v*a[j] for v in a]
 for i,u in enumerate(M):
  if u[j]:M[i]=[x-u[j]*y for x,y in zip(u,a)]
 for k,u in D.items():
  if u[j]:D[k]=[x-u[j]*y for x,y in zip(u,a)]
 D[j]=a
assert not any(any(a) for a in M)
assert len(P)==6
V=[]
for j in range(64):
 if j in D:V.append([D[j][-1],*[-D[j][k] for k in P]])
 else:V.append([0,*[int(j==k) for k in P]])
for n in range(4):
 print('A-slice',n)
 for b in range(4):
  print(V[16*n+4*b:16*n+4*b+4])
def flat(a):
 V1=[[[0]*7 for _ in range(16)] for _ in range(4)]
 for (i,j,k),v in zip(product(range(4),repeat=3),V):
  a0=(i,j,k);j0,k0=[n for n in range(3) if n!=a]
  V1[a0[a]][4*a0[j0]+a0[k0]]=v
 return V1
for a in range(3):
 H=flat(a)
 f=lambda v:tuple(v[1:])
 print('flat',a)
 print('fixed nonzero',[(i,j,v[0]) for i,L in enumerate(H) for j,v in enumerate(L) if not any(f(v)) and v[0]])
 print('constant zeros',sum(not any(v) for L in H for v in L))
out={'free_coeff_ids':P,'coefficients_const_and_6':V}
(Path(__file__).resolve().parent/'central_universal_affine_result.json').write_text(json.dumps(out,indent=2)+'\n')
