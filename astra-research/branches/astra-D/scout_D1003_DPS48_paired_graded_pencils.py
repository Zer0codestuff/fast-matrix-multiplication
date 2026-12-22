#!/usr/bin/env python3
"""Local graded rep contacts for the persistent physical pairing."""
from pathlib import Path
import numpy as np,json
from sympy import Matrix
from itertools import combinations
from verify_D873_DPS48_full_tangent import raw
E=json.loads(Path('verify-D997-DPS48-generic-torus-involution.json').read_bytes())
T,ds,_=raw();A=T.reshape(48,3,4,4)
p=E['permutation']+E['core_permutation_at_base']
reps=[i for i,j in enumerate(p)if i<j]
G=[Matrix(4,4,[int(str(x).replace('x*y','1'))for l in W for x in l])for W in E['exact_projector_twists']]
U=[Matrix.hstack(*((X-Matrix.eye(4)).nullspace()+(X+Matrix.eye(4)).nullspace()))for X in G]
I=[X.inv()for X in U]
A= [[I[a]*Matrix(A[i,a].tolist())*U[(a+1)%3]/ds[a]for a in range(3)] for i in range(48)]
for i in range(48):
 for a in range(3):
  b=A[i][a];c=A[p[i]][a];Q=Matrix.diag(1,1,-1,-1)
  d=Q*b*Q
  r=next(c[j]/d[j] for j in range(16)if d[j])
  assert c==r*d
def vec(T,p):
 return [T[i,j] for i in range(4)for j in range(4)if (i>=2)^(j>=2)==p]
def tag(V):
 s=next((x for x in V if x),None)
 return tuple(str(x/s)for x in V)if s else None
O=[]
for a in range(3):
 T0=[[tag(vec(A[i][a],p))for p in (False,True)]for i in reps]
 cnt=[];lo=[];zz=[]
 for i,j in combinations(range(24),2):
  C=T0[i];D=T0[j]
  m=sum(x==y for x,y in zip(C,D))
  if m==2 and all(C):cnt.append((reps[i],reps[j]))
  elif m==2:zz.append((reps[i],reps[j]))
  elif m==1:lo.append((reps[i],reps[j],int(C[1]==D[1])))
 print(a,'both nonzero aligned',cnt,'same zero pattern/main',zz,'one contact',len(lo),'zeros',[(reps[i],x==None,y==None)for i,(x,y) in enumerate(T0)if x==None or y==None],flush=True)
 O.append(dict(axis=a,paired_contacts_nonzero=cnt,one_shared=lo,one_zero_and_full_shared=zz))
B=dict(representatives=reps,core_slots=[i for i in reps if i>=32],full_labels=p,
    transformed_factor_matrices=[[[str(v)for v in A[i][a]]for a in range(3)]for i in reps],
    grading_eigenbasis_transforms=[list(map(str,g))for g in U],findings=O)
Path('scout-D1003-DPS48-paired-graded-pencils.json').write_text(json.dumps(B,indent=2)+'\n')
