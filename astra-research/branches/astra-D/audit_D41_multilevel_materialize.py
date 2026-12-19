"""Write exact physical FMMQ1 D41 witnesses from independently hash-pinned leaves."""
from pathlib import Path
from itertools import product,permutations,accumulate
from fractions import Fraction as F
from collections import defaultdict,Counter
from sympy import Matrix
from functools import lru_cache as memo
import json,gzip,sys,hashlib,time,shutil
from audit_D41_public_leaf_export import normal,encode
from audit_E45_adaptive_physical_replay import header,rec
from audit_D38_multilevel_outer_flags import read_atom,E,D0

def run(goal):
 J=json.loads(Path('audit_D41_retarget_baseline_expanded_p3_d5_result.json').read_text())
 W=next(q for q in J['winners']if tuple(q['shape'])==goal)
 O=W['old_allocation'];Q=O['outer_shape'];pi=W['permutation']
 P=W['partitions'];assert tuple(map(sum,P))==goal
 D={z.get('file'):z for z in json.load(open(D0.parents[2]/'.local/ref/renew/solven.json'))['schemes']if z.get('file')}
 X=json.loads((E/'E48-exact-outer-rational-gauge-masks.json').read_text())[W['source_id']]['source'];R=X['shape']
 G=[None]*3
 for j,k in enumerate(pi):G[k]=Matrix(W['axis_gauges'][j])
 Ti=read_atom(R,D[X['file']]);T=[]
 for Z in Ti:
    U=[G[j].inv()*Z[j]*G[(j+1)%3]for j in range(3)]
    Y=[U[a]if (a+1)%3==b else U[b].T for a,b in zip(pi,pi[1:]+pi[:1],strict=True)]
    T.append(tuple(tuple((i,j,F(str(M[i,j])))for i,j in product(range(M.rows),range(M.cols))if M[i,j])for M in Y))
 A=defaultdict(F)
 for U in T:
    for (i,j,a),(j0,k,b),(k0,i0,c)in product(*U):A[(i,j),(j0,k),(k0,i0)]+=a*b*c
 assert {e:v for e,v in A.items()if v}=={((i,j),(j,k),(k,i)):1 for i,j,k in product(*map(range,Q))}
 offset=[list(accumulate((0,*x)))for x in P]
 inv={tuple(z['shape']):z for z in json.loads(Path('audit_D41_public_leaf_export_result.json').read_text())}
 @memo(None)
 def inner(K):
    z=inv[tuple(sorted(K))];h=hashlib.sha256();V=[]
    with gzip.open(Path('D41-pinned-public-leaves')/z['output'],'rb')as f:
      line=f.readline();h.update(line);L,n=header(line);assert L==tuple(z['shape']) and n==z['active']
      p=next(p for p in permutations(range(3))if tuple(L[r]for r in p)==K)
      for line in f:
       h.update(line);a,U=rec(line);J0=[]
       for j in range(3):
         q=p[j];b=p[(j+1)%3]
         if (q+1)%3==b:Y=U[q]
         else:Y=[((i%L[q])*L[b]+i//L[q],v)for i,v in U[b]]
         J0.append(sorted(Y))
       V.append((a,J0))
    assert len(V)==n and h.hexdigest()==z['sha256_uncompressed'];return V,z
 t=time.perf_counter();basename='x'.join(map(str,goal))+f'_m{W["new"]}_Q_D41-three-level-outer'
 dest=Path(basename+'.txt.gz');part=Path(basename+'.partial.gz');N=0;rows=[];C={}
 with gzip.GzipFile(filename=str(part),mode='wb',mtime=0,compresslevel=3)as g:
  for s,U in enumerate(T):
    K=tuple(min(max(P[j][a]for a,b,c in U[j]),max(P[j][b]for a,b,c in U[(j-1)%3]))for j in range(3));L,z=inner(K);M=[]
    for j in range(3):
      k=(j+1)%3
      M.append([tuple(((offset[j][a]+i)*goal[k]+offset[k][b]+h,c)for a,b,c in U[j]if i<P[j][a]and h<P[k][b])for i,h in product(range(K[j]),range(K[k]))])
    F0=N
    for w,V in L:
      S=[]
      for j,X0 in enumerate(V):
       wj,U0=normal([(k,c*a)for i,c in X0 for k,a in M[j][i]])
       if not wj:break
       w*=wj;S.append(U0)
      if len(S)!=3:continue
      g.write(encode(w,S));N+=1
    C[tuple(sorted(K))]=C.get(tuple(sorted(K)),0)+1
    rows.append(dict(term=s,effective_shape=K,active=N-F0,expected=len(L),leaf=z));print(s,K,N-F0,N,time.perf_counter()-t,flush=True)
 assert C=={tuple(k):v for k,v,r in W['leaf_histogram']} and N<=W['new']
 # This witness uses all literal terms; assert no ranking label changes.
 assert N==W['new']
 h0=f'FMMQ1 {goal[0]} {goal[1]} {goal[2]} {N}\n'.encode();h=hashlib.sha256(h0)
 with dest.open('wb')as f:
    with gzip.GzipFile(fileobj=f,mode='wb',mtime=0,compresslevel=3)as g:g.write(h0)
    with part.open('rb')as z:shutil.copyfileobj(z,f)
 with gzip.open(part,'rb')as f:
    while (line:=f.read(1<<20)):h.update(line)
 part.unlink()
 A0=dict(shape=goal,rank=N,old=W['old'],artifact=dest.name,sha256_uncompressed=h.hexdigest(),outer_rows=prod(Q)**2,outer=X,outer_permutation=pi,partitions=P,gauges=W['axis_gauges'],terms=rows)
 Path(basename+'-certificate.json').write_text(json.dumps(A0,indent=2)+'\n');print({k:v for k,v in A0.items()if k!='terms'},flush=True)
if __name__=='__main__':
 from math import prod
 run(tuple(map(int,sys.argv[1].split(','))))
