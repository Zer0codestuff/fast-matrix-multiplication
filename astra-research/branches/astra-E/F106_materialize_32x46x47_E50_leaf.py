"""Exact E50 Hopcroft–Kerr stencil at 32×46×47; all explicit leaves."""
from pathlib import Path
from itertools import product, permutations, accumulate
from collections import Counter, defaultdict
from fractions import Fraction as F
import json,sys,gzip,time,hashlib,shutil
from F86_compile_five_stock_sources import exported, dump
from F04_materialize_grouped_outer import from_file,put
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from F46_materialize_wide_cross_group import emit
from merge_weighted_pairs_exact import write
from five_cut_transport import ROOT
p=Path(__file__).parent

def run():
 t0=time.perf_counter();q=(2,3,3);D=(32,46,47);W=((16,16),(16,16,14),(16,16,15));Z=tuple(list(accumulate((0,*c)))for c in W);assert tuple(map(sum,W))==D;
 id='constructed/section3/2x3x3-r15-hk71-d169dc7.json';J=next(s for s in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if s.get('file')==id);T=[tuple(C(V.tolist())for V in U)for U in outer_read(q,J)];assert check_q(q,T);T=[tuple(dict(((i,j),F(str(U[i,j])))for i,j in product(range(U.nrows()),range(U.ncols()))if U[i,j])for U in X)for X in T]
 sm=p/'14x15x16_m2010_Q_F106-primary.txt.gz';raw=ROOT/'.local/ref/FastMatrixMultiplication/schemes/results/Q/14x15x16_m2010_Q.json';K,Q=exported(raw);assert K==(14,15,16)and len(Q)==2010;H=put(sm,K,2010,iter(Q));print('public perm raw',H,flush=True)
 leaves={ (14,15,16):sm,(15,16,16):ROOT/'.local/rebuilt/15x16x16_m2172_Q.txt.gz',(14,16,16):p.parent/'astra-C'/'14x16x16_m2098_triangle_bridge_Q.txt.gz',(16,16,16):p/'16x16x16_m2228_Q_even_F07-inner-LITA.txt.gz'};L={};res=[];records=[];body=p/'F106-leaf-32x46x47-body.tmp.gz';cnt=0;nom=0
 with gzip.GzipFile(filename=body,mode='wb',mtime=0,compresslevel=2)as z:
  for i,A in enumerate(T):
   K=tuple(min(max(W[j][x]for x,y in U),max(W[j][y]for x,y in T[i][(j+2)%3]))for j,U in enumerate(A));L0=[];nomleaf=leaves[tuple(sorted(K))];M=[]
   if K not in L:L[K]=from_file(nomleaf,K)[1]
   R=L[K];nom+=len(R);n0=cnt
   for j,U in enumerate(A):
      k=(j+1)%3;M.append([tuple(((Z[j][x]+a)*D[k]+Z[k][y]+b,c)for (x,y),c in U.items()if a<W[j][x]and b<W[k][y])for a,b in product(range(K[j]),range(K[k]))])
   for w,V in emit(R,M):write(z,w,V);cnt+=1
   rec=dict(term=i,leaf=K,shape=K,nominal=len(R),active=cnt-n0,source=str(nomleaf),hash=hashlib.sha256(gzip.open(nomleaf,'rb').read()).hexdigest());records.append(rec);print(rec,time.perf_counter()-t0,flush=True)
 assert nom==32612,(nom,cnt);A0=f'FMMQ1 32 46 47 {cnt}\n'.encode();f=p/f'32x46x47_m{cnt}_Q_F106-E50-physical.txt.gz';h=hashlib.sha256(A0)
 with gzip.GzipFile(filename=f,mode='wb',mtime=0,compresslevel=2)as z,gzip.open(body,'rb')as a:
    z.write(A0)
    while True:
       b=a.read(1<<20)
       if not b:break
       h.update(b);z.write(b)
 body.unlink();R=dict(shape=D,rank=cnt,nominal=nom,archive=f.name,raw_sha=h.hexdigest(),outer=id,outer_Brent=(2*3*3)**2,allocation=W,leaves=records);(p/'F106-E50-32x46x47-leaf-certificate.json').write_text(json.dumps(R,indent=2)+'\n');print({k:v for k,v in R.items()if k!='leaves'},flush=True)
if __name__=='__main__':run()
