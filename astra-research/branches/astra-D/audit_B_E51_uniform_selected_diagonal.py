"""Audit the weighted C-row identity including the absent selected diagonal."""
from pathlib import Path
import inspect,sys,json
from fractions import Fraction as F
from collections import defaultdict
D=Path(__file__).resolve().parent
B=D.parent/'astra-B';sys.path.insert(0,str(B))
import compile_E35_odd_steiner as S
from complete_fmm_crop import rows
D0=S.build_map.__globals__.copy()
src=inspect.getsource(S.build_map)
assert src.count('metadata_K,metadata_K) if i!=j')==1
exec(src.replace('metadata_K,metadata_K) if i!=j','metadata_K,metadata_K)'),D0)
changed=D0['build_map']
def run(d,K):
 n=2*d+1;t=d-2
 P,Q=S.rebase(n);Fill,V=S.explicit_completion(n,(0,));old=S.drops(d,(0,),True)
 proj=(0,d,tuple(j+d for j in K))
 Tc,U,Y=changed(n,2,V,Fill,P,Q,True,True,old,tuned=True,external=True,project=proj,metadata_K=tuple(range(d+1)))
 R=rows(Tc);checks=0;counts=[]
 for h in K:
  O=defaultdict(F)
  for j in range(d+1):
    A=R((S.N(Tc,Y[2,h,j])+S.N(Tc,Y[3,h,j])).x);w=-t if j==d else 1
    if j in K:assert not A,(d,h,j)
    for i,z in A.items():O[i]+=w*z
    checks+=len(A)
  assert not any(O.values())
  counts.append(len(O))
 return dict(d=d,S=K,selected_diagonal_verified=len(K),all_selected_column_vanishing=len(K)**2,all_weighted_row_sums_zero=len(K),checked_nonzero_coefficients=checks,support_union_sizes=counts)
if __name__=='__main__':
 R=[]
 for d,K in [(5,(3,)),(7,(3,5)),(10,(3,4,7)),(16,(3,4,5)),(16,tuple(range(3,15)))]:
   R.append(run(d,K));print(R[-1],flush=True)
   Path('audit_B_E51_uniform_selected_diagonal_result.json').write_text(json.dumps(R,indent=2)+'\n')
