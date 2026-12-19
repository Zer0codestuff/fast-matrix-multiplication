"""Physical Z export for D58's integral ragged grouping over pinned local Z/ZT leaves."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import hashlib,json,sys,time
from audit_D57_common_group_missing_axis_shear import changed,verify
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_E_F03_common_factor import profile
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import group_maps,emit
from audit_D51_materialize_integral import dense,pbase
V=json.loads((D/'audit_D58_integral_ragged_group_prices_result.json').read_text())['cases']
P={'_'.join(p.name.split('_')[:2]):p for b in (pbase/'Z',pbase/'ZT',pbase.parent/'known/avivorly')for p in b.glob('*.json')}
def run(M):
 c=next(z for z in V if tuple(z['orientation'])==M);a,b,t,y=c['shear_and_wide_mask'];t=F(t);assert t.denominator==1
 A0=changed(a,b,t)if t else A;v=verify((a,b,t));W=[[M[0]//Q[0]]*Q[0],[M[1]//Q[1]]*Q[1],[M[2]//Q[2]+bool(y&(1<<i))for i in range(Q[2])]]
 assert tuple(map(sum,W))==M;B=[list(accumulate((0,*x)))for x in W];H=profile(A0,W);L={};J=[];k=0
 for q,n,r in c['leaf_histogram']:
  q=tuple(q);s='x'.join(map(str,sorted(q)))+f'_m{r}';p=P[s];K,T=orient(dense(p),q);assert len(T)==r
  L[q]=T;J.append(dict(shape=q,rank=r,repetitions=n,file=str(p.relative_to(pbase.parent)),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest()));k+=r*n
 C=[];O=Counter()
 def out():
  for g in groups:
   K,X=group_maps(A0,g,W,B,M,H);n=0
   for w,U in emit(L[K],X):assert w.denominator==1;n+=1;yield w,U
   O[K]+=n;C.append(dict(pair=g,leaf_dims=K,active=n))
 name='x'.join(map(str,M))+f'_m{k}_Z_D58-ragged';sha=save(D/(name+'.txt.gz'),M,k,out());assert sum(O.values())==k==c['rank'];assert O=={tuple(q):r*n for q,n,r in c['leaf_histogram']}
 (D/(name+'-certificate.json')).write_text(json.dumps(dict(**c,outer_coefficients=v,partitions=W,outer_det=1,leaves=J,groups=C,sha256_uncompressed=sha,clearing_D=1),indent=2)+'\n');print(name,sha,flush=True)
if __name__=='__main__':
 for z in sys.argv[1:]:run(tuple(map(int,z.split(','))))
