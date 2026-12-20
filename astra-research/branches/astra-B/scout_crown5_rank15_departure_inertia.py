"""Numerical inertia scout: exact arithmetic proof would be separate."""
from itertools import combinations
from pathlib import Path
import numpy as np
from random import Random
import json
from audit_E35_crown_weight9_duplicate_uniform_rank import build
from certify_crown6_two_exception_deletion_macaulay import rcols
def run():
 p=65521;n=10;Q=list(combinations(range(5),3));P=list(combinations(range(5),2))
 def orient(t):return (-1)**sum(x>y for i,x in enumerate(t)for y in t[i+1:])
 C=[]
 for e in P:
  f=tuple(x for x in range(5)if x not in e)
  C.extend((Q.index(f)*n+i,orient(e+f))for i in range(n))
 inertia=lambda R:tuple(int(np.count_nonzero(q))for q in (np.linalg.eigvalsh(R)>1.e-7,np.linalg.eigvalsh(R)<-1.e-7))
 test=[('local-A',[(0,1,0)]),('local-mix',[(0,1,2)]),('two-A',[(0,1,0),(2,1,0)]),('two-same',[(0,1,1),(2,1,1)]),('two-mix',[(0,1,2),(2,2,1)]),('three',[(j,1+j,2+j*j)for j in range(3)]),('many',[(j,j,1+j*j)for j in range(5)])]
 O=[]
 for seed in range(129085,129125):
  G,_,X0=build(5,seed);F=np.asarray([[a*x for x in G[j]]for j,a in C],dtype=np.int64)
  if len(I:=rcols(F%p,p))!=81:continue
  M=F[np.ix_(I,I)].astype(float);N0=inertia(M);Inv=np.linalg.inv(M)
  X0=np.asarray(X0,dtype=float);A=X0[:,:5].sum(axis=1);B=X0[:,5:].sum(axis=1);H=[5*X0[:,0]-A,5*X0[:,5]+A,A+B]
  R=[]
  for key,D in test:
   z=np.ones(n,dtype=float)
   for i,x,y in D:z[i]+=x;z[i+5]+=y
   z[5:]+=(z[:5].sum()-z[5:].sum())/5
   W=X0@z;V=[]
   for e,f in combinations(H,2):
    Q0=[np.linalg.det(np.stack([W[list(q)],e[list(q)],f[list(q)]]))for q in Q]
    V.append([a*Q0[j//n]*z[j%n]for i in I for j,a in [C[i]]])
   J=np.array(V);B0=J@Inv@J.T
   a,b=inertia(B0);R.append([key,[a,b],[N0[0]+b,N0[1]+a],max(N0[0]+b,N0[1]+a)>42])
  O.append([seed,N0,R])
  print(*O[-1],flush=True)
 Path('B-E35-CROWN5-RANK15-DELETE-TERM-INERTIA-SCOUT.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':run()
