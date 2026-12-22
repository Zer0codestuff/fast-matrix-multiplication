"""Exact infinitesimal stabilizers of both distinct native integer core tensors."""
from pathlib import Path
from itertools import product
from math import prod
from collections import Counter
import json
from flint import fmpq as Q,fmpq_mat as M,nmod_mat
p=Path(__file__).parent
A=json.loads((p.parent/'f421-replay/residual16_binary_exact_projection.json').read_text())['physical_coordinate_slices']
D=json.loads((p.parent/'f429-replay/verify_F429_D961_integer17_and_M4_integer49.json').read_text())['slots'][32:]
E=json.loads((p.parent/'f437-replay/verify_F442_actual_D1069_integer17.json').read_text())[1]['integer_core_factors']
I=list(product(range(8),repeat=3))
P=list(product(range(3),range(8),range(8)))
U=[]
for name,S in [('exceptional',D),('original',E)]:
 X={x:sum(prod(a[j][A[j][x[j]]]for j in range(3))for a in S)for x in I}
 J=[]
 for x in I:
  J.append([X[x[:a]+(j,)+x[a+1:]]if x[a]==i else 0 for a,i,j in P])
 for pp in [0,2,3,5,7,11,101]:
  K=M(J)if pp==0 else nmod_mat(J,pp)
  print(name,'char',pp,'Lie dim',192-K.rank(),flush=True)
 M0,k=M(J).rref();X0=M0.entries()
 R=[X0[192*i:192*(i+1)]for i in range(k)]
 J0=[next(j for j,v in enumerate(r)if v)for r in R]
 ker=[]
 for j in range(192):
  if j in J0:continue
  Z=[Q(0)]*192;Z[j]=Q(1)
  for i,r in zip(J0,R):Z[i]=-r[j]
  assert all(not sum(a*b for a,b in zip(z,Z))for z in J)
  K=[Z[64*j:64*(j+1)]for j in range(3)]
  L=[M([r[8*i:8*(i+1)]for i in range(8)]).charpoly().factor()for r in K]
  print(name,'tangent support',Counter(a for (a,_,_),v in zip(P,Z)if v),'spectrum',L,flush=True)
  ker.append(list(map(str,Z)))
 U.append(dict(name=name,lie_null=ker))
(p/'scout_F466_core_continuous_stabilizers.json').write_text(json.dumps(U,indent=2)+'\n')
