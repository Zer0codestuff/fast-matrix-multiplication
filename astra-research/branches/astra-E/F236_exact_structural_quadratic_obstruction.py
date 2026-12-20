"""Small rational structural certificate of the full c411 scheme's second-order obstruction."""
from collections import defaultdict,Counter
from itertools import product,combinations
from fractions import Fraction
from pathlib import Path
import json,time,sys
from F86_compile_five_stock_sources import exported
from F176_full_tensor_nine_columns_cross_group import unpack
from F68_block_channel_transfer_scout import check_q
from F175_r45_independent_receiver_atlas import p
from five_cut_transport import ROOT

def run(path,which):
  J=json.loads(Path(path).read_text());q,S=exported(ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'/J['source']);T=unpack(q,S);assert check_q(q,T);n=len(T)
  d=[q[k]*q[(k+1)%3]for k in range(3)];t=sum(d);O=[0,d[0],d[0]+d[1],t]
  original=[[{i:Fraction(str(w))for i,w in enumerate(A.entries())if w}for A in U]for U in T]
  v=J['tangent'][which];V=[[{}for _ in range(3)]for _ in T]
  for i,w in v:
     g,k=divmod(i,t);j=max(j for j in range(3)if O[j]<=k);V[g][j][k-O[j]]=Fraction(w)
  F1=defaultdict(Fraction);F2=defaultdict(list)
  for g,(A,B) in enumerate(zip(original,V,strict=True)):
     for i in range(3):
        W=A[:];W[i]=B[i]
        for (i,u),(j,v0),(k,w) in product(*(a.items()for a in W)):F1[i,j,k]+=u*v0*w
     for i,j in combinations(range(3),2):
        k=3-i-j;W=B[:];W[k]=A[k]
        for (a,u),(b,v0),(c,w) in product(*(V.items()for V in W)):F2[a,b,c].append((g,i,j,u*v0*w))
  assert not any(F1.values())
  O0=[]
  for a,L in F2.items():
     z=sum(q[-1]for q in L)
     if not z:continue
     # The derivative in arbitrary direction in a coefficient row is zero
     # iff no term has the other two requested coordinates simultaneously.
     witnesses=[[g for g,A in enumerate(original)if a[i]in A[i] and a[j]in A[j]]
                for i,j in combinations(range(3),2)]
     if any(witnesses):continue
     O0.append(dict(coordinate=a,local_physical_indices=[list(divmod(a[i],q[(i+1)%3]))for i in range(3)],quadratic=str(z),jacobian_two_fixed_factors_nonzero=witnesses,
                    quadratic_contributions=[(g,i,j,str(w))for g,i,j,w in L]))
  assert O0
  Q=dict(source=J['source'],tangent_basis_column=which,exact_nonzero_tangent_entries=len(v),checked_first_order_positions=len(F1),structurally_zero_J_rows_with_nonzero_quadratic=O0,
         proof='For each shown row no term can contribute to the derivative in any direction, since no two requisite fixed coordinates coexist. Along displayed first-order direction coefficient t^2 is a nonzero integer. Arbitrary second-order changes contribute only via the zero derivative row. Full affine equation scheme is therefore not formally smooth at point. No claim for the reduced subscheme.')
  (p/'F236-C411-EXACT-STRUCTURAL-OBSTRUCTION.json').write_text(json.dumps(Q,indent=2)+chr(10));print(Q,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2])if len(sys.argv)>2 else 263)
