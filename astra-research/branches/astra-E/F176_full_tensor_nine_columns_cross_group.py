"""Full-tensor common-half transfer scout on public 3×3×9/r63 charts (scalar rank objective)."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
import json,time,sys,hashlib
from fractions import Fraction as F
from flint import fmpq_mat,fmpq
from F86_compile_five_stock_sources import exported
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from F40_cross_group_rank_substitution import cols,rows,sha,replay,rankfactor
from F149_shared_half_independent_receivers import search as independent
from F150_shared_half_multiple_pivots import search as multi
from F165_independent_half_designated_multidrop import search as multidrop
from F04_materialize_grouped_outer import put
from compose_E20_exact_rectangular import pack,permute
from five_cut_transport import ROOT
p=Path(__file__).parent

def unpack(q,V):
 R=[]
 for w,U in V:
      F0=[fmpq_mat(q[j],q[(j+1)%3])for j in range(3)]
      for j,Z in enumerate(U):
         for a,b in Z:F0[j][a//F0[j].ncols(),a%F0[j].ncols()]=fmpq(str(w*b if j==0 else b))
      R.append(tuple(F0))
 return R
def shape_back(q,M,groups,N):
 V=[]
 for M0,g in zip(M,groups,strict=True):
   a=g[0]
   L,R=rankfactor(M0);n=L.ncols();S=[{i:F(str(v))for i,v in enumerate(N[a].entries())if v}]
   for j in range(n):
    w=[S[0],{i:F(str(L[i,j]))for i in range(L.nrows())if L[i,j]},{i:F(str(R[j,i]))for i in range(R.ncols())if R[j,i]}]
    V.append((F(1),tuple(w)))
 return pack(q,V)
def run():
  t0=time.perf_counter();root=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results'
  data=[];seen=set()
  for f in sorted(root.glob('*/3x3x9_m63*.json')):
     try:q,V=exported(f)
     except (AssertionError,ValueError,TypeError,KeyError):continue
     sig=tuple((str(w),tuple(tuple(z)for z in U))for w,U in V)
     if sig in seen:continue
     seen.add(sig);R=unpack(q,V)
     if not check_q(q,R):continue
     data.append((str(f.relative_to(root)),q,R))
  print('primary exact sources',len(data),flush=True)
  result=[];best=63
  for source,q,R in data:
   for h in range(3):
     Q=q[h:]+q[:h];T=[O[h:]+O[:h]for O in R];S=[next(x for x in O[0].entries()if x)for O in T];N=[O[0]/c for O,c in zip(T,S,strict=True)];P=defaultdict(list)
     for i,A in enumerate(N):P[tuple(A.entries())].append(i)
     groups=list(P.values());n=len(groups);A0=fmpq_mat([[N[x[0]].entries()[j] for x in groups]for j in range(Q[0]*Q[1])])
     M=[]
     for g in groups:
        U=fmpq_mat(Q[1]*Q[2],Q[2]*Q[0])
        for i in g:U+=fmpq_mat([[S[i]*x*y for y in T[i][2].entries()]for x in T[i][1].entries()])
        M.append(U)
     old=sum(A.rank()for A in M);P0=[list(range(min(Q[1]*Q[2],Q[2]*Q[0])+1))for g in groups];moves=[];stats=[];orig=M[:]
     for k in range(5):
       U,S0=independent(M,A0,P0);V,S1=multidrop(M,A0,P0);Z,S2=multi(M,A0,P0,3,1)
       D=[(B[1]['after'],B)for B in (U,V,Z)if B is not None];stats.append(dict(independent=S0,designated=S1,multi=S2))
       if not D:break
       cost,K=min(D,key=lambda x:x[0]);M=K[0];moves.append(K[1]);replay(A0,orig,M)
     n0=sum(A.rank()for A in M);data0=dict(source=source,orientation=Q,baseline=old,after=n0,groups=n,group_sizes=dict(Counter(map(len,groups))),moves=moves,stats=stats)
     if n0<best:
        D,Z=shape_back(Q,M,groups,N);D,Z=permute((D,Z),next(v for v in permutations(range(3))if tuple(D[j]for j in v)==(3,3,9)))
        assert D==(3,3,9)and len(Z)==n0
        assert check_q(D,unpack(D,Z));name=f'3x3x9_m{n0}_Q_F176-full-cross-group.txt.gz';h0=put(p/name,D,n0,iter(Z));data0['archive']=name;data0['raw_sha']=h0;best=n0
     result.append(data0);print({a:b if a!='moves'else len(b)for a,b in data0.items()},flush=True)
     (p/'F176-FULL-NINE-COLUMN-TENSOR-SCOUT.json').write_text(json.dumps(dict(results=result,best=best,seconds=time.perf_counter()-t0,scope='Existing public exact 3×3×9/r63 source decompositions and all 3 cyclic anchors; finite common-half rank transfers from priced full tensor; no global negative claim.'),indent=2)+chr(10))
if __name__=='__main__':run()
