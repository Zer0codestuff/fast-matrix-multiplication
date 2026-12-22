#!/usr/bin/env python3
"""Exact common-conjugation invariant base normal covectors, separately by balanced groups."""
from pathlib import Path
src=Path('verify_D795_Jacobian_and_conditional_gauges.py').read_text().split('out=dict')[0]
exec(src)
from flint import fmpq_mat

H=sp.Matrix([[-1,-2],[2,1]])
E=[]
for zz in coord(2):
 cols=[]
 for j in range(3):
  mv=sp.zeros(2);mv[zz[j]//2,zz[j]%2]=1
  AA=H*mv-mv*H
  v=[0]*64
  for x in range(4):
   z0=list(zz);z0[j]=x
   v[16*z0[0]+4*z0[1]+z0[2]]=AA[x]
  cols.append(v)
 E.append([sum(v) for v in zip(*cols)])
L=sp.Matrix(E)
M0=JK.T.col_join(L)
Ys=[]
ranks0=[]
cohorts=[[0],[1,2,6],[3,4,5]]
for mask in cohorts:
    q=sp.Matrix([a if (i%28)//4 in mask else 0 for i,a in enumerate(rhs)]).col_join(sp.zeros(64,1))
    Aug=fmpq_mat([[str(z) for z in row] for row in M0.row_join(q).tolist()])
    R,rank=Aug.rref()
    assert rank==64
    Y=sp.Matrix([sp.Rational(str(R[i,64])) for i in range(64)])
    assert M0*Y==q
    Ys.append(Y);ranks0.append(rank)
Yall=Ys[0]+Ys[1]+Ys[2]
assert JK.T*Yall==rhs and L*Yall==sp.zeros(64,1)
out=dict(common_rot_generator=[int(a) for a in H],average_groups=cohorts,cohort_equations=[148]*3,
         all_common_invariant_base_Y=[str(x) for x in Yall],
         special_common_invariant_base_Y=[str(x) for x in Ys[0]],
         cycle_common_invariant_base_Y=[[str(x) for x in y] for y in Ys[1:]],augmented_ranks=ranks0)
Path('verify-D805-common-rotation-normal-split.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps({k:v for k,v in out.items() if not k.endswith('_Y')}))
