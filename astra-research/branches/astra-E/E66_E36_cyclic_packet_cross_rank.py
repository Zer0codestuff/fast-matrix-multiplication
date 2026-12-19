"""A contraction with full special-coordinate cross rank for symmetric substitution."""
from pathlib import Path
from random import Random
from fractions import Fraction as F
import json
from flint import fmpq_mat
from E36_odd_edge_defect_abstract import abstract
p=Path(__file__).resolve().parent
def run():
  W=[11,12,13,14,17,18,19,20];D=sorted(set(range(21))-set(W));T=abstract();J={}
  for w,*Q in T:
     Z=[(m,j)for m,U in enumerate(Q)for j in W if U[j]]
     if not Z:continue
     m,j,=Z[0];assert len(Z)==1 and sum(map(bool,Q[m]))==1
     if m!=0:continue
     J[j]=(w*Q[m][j],[Q[1][k]for k in D],[Q[2][k]for k in D])
  assert set(J)==set(W)
  rg=Random(139871)
  for rep in range(32):
    b=[rg.randrange(-3,4)for k in D];C=[]
    for j in W:
        w,U,V=J[j];a=sum(x*y for x,y in zip(U,b,strict=True));c=sum(x*y for x,y in zip(V,b,strict=True))
        C.append([w*(a*v-c*u)for u,v in zip(U,V,strict=True)])
    r=fmpq_mat([[str(z)for z in q]for q in C]).rank();print(rep,b,r,flush=True)
    if r==8:
       (p/'E66-E36-cyclic-packet-cross-rank-Q.json').write_text(json.dumps(dict(W=W,D=D,b=b,cross=[[str(x)for x in q]for q in C],rank=r),indent=2)+'\n');return
if __name__=='__main__':run()
