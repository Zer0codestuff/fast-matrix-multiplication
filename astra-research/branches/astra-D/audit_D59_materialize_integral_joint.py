"""Physical Z export for D59's jointly gauged ragged group estimates with available pinned leaves."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate
from pathlib import Path
import hashlib,json,sys,time
from sympy import Matrix,eye
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_E_F03_common_factor import profile
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import group_maps,emit
from audit_D51_materialize_integral import dense,pbase
mode='D60'if sys.argv[1:2]==['D60']else 'D59'
V=json.loads((D/('audit_D60_integral_group_p4_budget_result.json' if mode=='D60' else 'audit_D59_integral_joint_ragged_result.json')).read_text())['cases']
args=sys.argv[2:]if mode=='D60'else sys.argv[1:]
P={'_'.join(p.name.split('_')[:2]):p for b in (pbase/'Z',pbase/'ZT',pbase.parent/'known/avivorly')for p in b.glob('*.json')}
def key(K,r):return 'x'.join(map(str,sorted(K)))+f'_m{r}'

def run(c):
 M=tuple(c['orientation']);G0=Matrix(c['A_gauge']);G2=eye(7);i,j,t,w=c['C_shear_wide_mask'];t=F(t)
 if t:G2[i,j]=int(t);assert t.denominator==1
 G=[G0,Matrix(c['B_gauge'])if 'B_gauge'in c else eye(4),G2];I=[x.inv()for x in G];T=[]
 for U in A:
  U0=[Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3)]
  U1=[I[j]*U0[j]*G[(j+1)%3]for j in range(3)];assert all(k.q==1 for Z in U1 for k in Z)
  T.append(tuple({(a,b):F(str(Z[a,b]))for a in range(Z.rows)for b in range(Z.cols)if Z[a,b]}for Z in U1))
 v=exact(T);W=c['partitions'];assert tuple(map(sum,W))==M;B=[list(accumulate((0,*x)))for x in W];H=profile(T,W);L={};J=[];k=0
 for q,n,r in c['leaf_histogram']:
  q=tuple(q);s=key(q,r);p=P[s];K,U=orient(dense(p),q);assert len(U)==r
  L[q]=U;J.append(dict(shape=q,rank=r,repetitions=n,file=str(p.relative_to(pbase.parent)),source_sha256=hashlib.sha256(p.read_bytes()).hexdigest()));k+=r*n
 C=[];O=Counter()
 def out():
  for g in groups:
   K,X=group_maps(T,g,W,B,M,H);n=0
   for w,U in emit(L[K],X,skip_zero=True):assert w.denominator==1;n+=1;yield w,U
   O[K]+=n;C.append(dict(pair=g,leaf_dims=K,active=n))
 U=list(out());n0=len(U);assert sum(O.values())==n0<=k==c['rank'];assert all(O.get(tuple(q),0)<=r*n for q,n,r in c['leaf_histogram']);name='x'.join(map(str,M))+f'_m{n0}_Z_{mode}-joint-ragged';sha=save(D/(name+'.txt.gz'),M,n0,iter(U))
 (D/(name+'-certificate.json')).write_text(json.dumps(dict(**c,budget_rank=k,actual_rank=n0,vanished=k-n0,outer_det=[str(x.det())for x in G],leaves=J,groups=C,sha256_uncompressed=sha,clearing_D=1),indent=2)+'\n');print(name,sha,flush=True)
if __name__=='__main__':
 L=[z for z in V if all(key(k,r)in P for k,m,r in z['leaf_histogram'])]
 if args:
  for p in args:run(next(z for z in L if tuple(z['orientation'])==tuple(map(int,p.split(',')))))
 else:
  print('locally reproducible direct candidates',len(L));
  for z in L[:12]:print(z)
