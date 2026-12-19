"""Finite exact row planes with many B rank-one factors on a prescribed 2×w short-square band."""
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
from random import Random
import sys,json,time
from flint import fmpq_mat
import numpy as np
from F04_materialize_grouped_outer import from_file
from F51_short_square_band_rays_fast import rank1,take
p=Path(__file__).parent

def run(nc):
 t0=time.time();source=p.parents[2]/'.local/odd2/22x22x23_m5413_Q.txt.gz';shape=(23,22,22);q,V=from_file(source,shape);n=22;k0=0;G=defaultdict(lambda:defaultdict(list))
 for i,(w,F) in enumerate(V):
    z=rank1(F[1],n)
    if z:
       a,b=z;G[a][b].append(i);k0+=1
 H=list(G);K=np.array(H,dtype=np.int64);B=max(abs(x)for v in H for x in v);assert 8*B**3<2**62;W=[sum(map(len,G[z].values()))for z in H];J={}
 for i,j in combinations(range(len(H)),2):
    X,Y=K[i],K[j];C=X[:,None]*Y[None,:]-Y[:,None]*X[None,:];a,b=map(int,np.argwhere(C)[0]);d=C[a,b]
    h=K[:,a]*Y[b]-K[:,b]*Y[a];v=K[:,b]*X[a]-K[:,a]*X[b];P=tuple(map(int,np.flatnonzero(((h[:,None]*X+v[:,None]*Y)==d*K).all(1))));assert i in P and j in P
    if P not in J:J[P]=(i,j)
 vv=sorted(J,key=lambda z:-sum(W[i]for i in z));print('rays',len(H),'distinct planes',len(J),'top rank-one',[(sum(W[i]for i in z),len(z))for z in vv[:20]],flush=True);obj={};rng=Random(5501)
 for cap in (20,10):
    best=[];winner=None;tested=0
    for z in vv[:nc]:
       if sum(W[i]for i in z)<=len(best):break
       C=defaultdict(list)
       for i in z:
         for b,R in G[H[i]].items():C[b]+=R
       r=fmpq_mat(list(C)).rank();ub=sum(W[i]for i in z)-max(0,r-cap)
       if ub<=len(best):continue
       ids,L,k=take(C,cap,rng);tested+=1
       if len(ids)>len(best):
          best=ids;winner=dict(row_basis=[H[i]for i in J[z]],column_space_basis=L,drop_indices=ids,rank=k,total_on_plane=sum(W[i]for i in z),all_col_rank=r,row_rays=len(z));print('width',cap,'kill',len(best),'plane',winner['total_on_plane'],'column rank',r,'sec',time.time()-t0,flush=True)
    obj[cap]=winner;assert winner
 J0=dict(source=str(source.relative_to(p.parents[2])),shape=shape,rank=5413,rankone=k0,all_planes=len(vv),checked_top=nc,best=obj,sec=time.time()-t0)
 (p/f'F55-E35-TWO-ROW-SHORT-SQUARE-BAND-RAYS-n{nc}.json').write_text(json.dumps(J0,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]))
