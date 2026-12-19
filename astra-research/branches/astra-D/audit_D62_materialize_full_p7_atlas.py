"""Physical Z/Q grouped witness from explicit D61 GL7 and priced exact pinned leaves."""
from collections import Counter
from fractions import Fraction as F
from itertools import accumulate,product
import gzip,hashlib,json,sys,time
from sympy import Matrix,eye
from audit_D57_common_group_missing_axis import Q,A,D,groups,S
from audit_D57_common_group_missing_axis_two_shears import exact
from audit_E_F03_common_factor import profile
from audit_D43_materialize_dyadic_6d_witness import save,orient
from audit_D57_materialize_missing_axis_shear import group_maps,emit
from audit_D51_materialize_integral import dense,pbase
from verify_tensor import read as brentread
ROOT=D.parents[2];V=json.loads((D/'audit_D62_price_strong_p7_flags_result.json').read_text())['results']
P={'_'.join(p.name.split('_')[:2]):p for b in (pbase/'Z',pbase/'ZT',pbase.parent/'known/avivorly')for p in b.glob('*.json')}
PATHS={(22,23,23):ROOT/'.local/odd1/22x23x23_m5700_Q.txt.gz',(22,23,24):D.parent/'astra-E/22x23x24_m6120_Q_F34-direct-append.txt.gz',(23,24,24):ROOT/'.local/rebuilt/23x24x24_m6392_Q.txt.gz',(24,24,24):D.parent/'astra-E/24x24x24_m6476_Q_even_F07S-inner-LITA.txt.gz',(24,24,25):D.parent/'astra-E/24x24x25_m6809_Q_odd_LITA_successive_defect_fill.txt.gz',(23,23,23):ROOT/'.local/oddbase/23x23x23_m6009_Q.txt.gz',(23,23,24):ROOT/'.local/expanded/23x23x24_m6310_Q.txt.gz',(23,24,25):D/'D41-pinned-public-leaves/23x24x25_m6698_Q_D41-pinned-leaf.txt.gz'}

def run(M,ring):
 mode=sys.argv[3]if len(sys.argv)>3 else 'D62'
 assert mode in ('D62','D64','D67')
 if mode=='D67':
  R=next(z for z in json.loads((D/'audit_D67_p4_seed_joint_p2_p7_result.json').read_text())if tuple(z['orientation'])==M);c=dict(R['final']);c['orientation']=R['orientation'];c['shape']=R['shape'];G=[Matrix(x)for x in c['gauges']];W=c['partitions']
 elif mode=='D64':
  c=next(z for z in json.loads((D/'audit_D64_joint_p2_p7_exact_price_result.json').read_text())['ranks']if tuple(z['orientation'])==M)
  G=[Matrix(x)for x in c['gauges']];W=c['partitions']
 else:
  c=next(z for R in V if R['ring']==ring for z in R['cases']if tuple(z['orientation'])==M);S0=c['gauge'];assert isinstance(S0,dict);G=[eye(2),eye(4),Matrix(S0['M'])]
  W=[[M[0]//2]*2,[M[1]//4]*4,[M[2]//7+int(i<c['threshold'])for i in range(7)]]
 I=[x.inv()for x in G];T=[]
 for U in A:
  X=[Matrix(Q[j],Q[(j+1)%3],lambda a,b: U[j].get((a,b),0))for j in range(3)]
  Y=[I[j]*X[j]*G[(j+1)%3]for j in range(3)]
  T.append(tuple({(a,b):F(str(S[a,b]))for a,b in product(range(S.rows),range(S.cols))if S[a,b]}for S in Y))
 assert all(abs(g.det())==1 and all(v.q==1 for v in g)for g in G);assert exact(T)==3136
 assert tuple(map(sum,W))==M;P0=[list(accumulate((0,*x)))for x in W];V0=profile(T,W)
 D0={};L={};r0=0
 for q,n,r in c['leaf_histogram']:
  q=tuple(q);k=tuple(sorted(q));K='x'.join(map(str,k))+f'_m{r}'
  if K in P:
   h,U=orient(dense(P[K]),q);path=P[K];sig=hashlib.sha256(path.read_bytes()).hexdigest()
  else:
   path=PATHS[k];h,U,rr,l,sig=brentread(path);assert l=='trace';h,U=orient((h,[(w,(X,Y,Z))for w,X,Y,Z in U]),q)
  assert h==q and len(U)==r;L[q]=U;D0[q]=(str(path.relative_to(ROOT)),sig);r0+=n*r
 assert r0==c['rank'];N=Counter();H=[];tm=time.time()
 def out():
  for g in groups:
   h,X=group_maps(T,g,W,P0,M,V0);m=0
   for w,U in emit(L[h],X):
    if ring=='Z':assert w.denominator==1
    yield w,U;m+=1
   assert m==len(L[h]);N[h]+=m;H.append(dict(pair=g,leaf_dims=h,active=m,types=D0[h],raw_widths=[V0[i]for i in g]));print(g,h,m,time.time()-tm,flush=True)
 name='x'.join(map(str,M))+f'_m{r0}_{ring}_{mode}-full-p7-atlas';J=dict(c);J.update(rank__verified=r0,outer_source=S['file'],ga_matrices=[[[str(v)for v in R]for R in g.tolist()]for g in G],orientation__trace=M,partitions=W,artifact=name+'.txt.gz',outer_coefficients=3136,groups=H)
 s=save(D/(name+'.txt.gz'),M,r0,out());assert N=={tuple(q):r*n for q,n,r in c['leaf_histogram']};J['sha256_uncompressed']=s
 (D/(name+'-certificate.json')).write_text(json.dumps(J,indent=2)+'\n');print(name,s,time.time()-tm,flush=True)
if __name__=='__main__':run(tuple(map(int,sys.argv[1].split(','))),sys.argv[2])
