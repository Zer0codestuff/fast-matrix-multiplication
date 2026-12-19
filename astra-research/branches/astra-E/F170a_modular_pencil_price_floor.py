"""Rigorous fixed-shape no-transfer Q price lower via all singleton ambient masks and modular pencils."""
from pathlib import Path
from itertools import product,combinations
from functools import lru_cache
from collections import Counter
from math import lcm
import numpy as np
from flint import fmpq_mat,nmod_mat
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import mat
from F40_cross_group_rank_substitution import cols,rows,sha
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F107_no_transfer_p7_r25_complete_AB import table
import json,time,sys
p=Path(__file__).parent
PR=(2,3,5,7,11)
@lru_cache(None)
def lines(n,p):
 return np.asarray([[0]*i+[1]+list(w) for i in range(n)for w in product(range(p),repeat=n-i-1)],dtype=np.int64)
def rowbasis(A):
 B,r=A.rref();return rows(B,list(range(r)))
def linear(B,T):
 return [sum((T[i,j]*B[j] for j in range(len(B))),fmpq_mat(B[0].nrows(),B[0].ncols()))for i in range(T.nrows())]
@lru_cache(None)
def certify(K,g,h,d):
 """Integral tuple of hxd pencil matrices. Anisotropy is tested over complete projective space."""
 if not K:return 0,None
 J=g-d
 if J<0:raise ValueError((g,d))
 n=len(K);P0=None
 if not J:
    r=fmpq_mat(K).rank();return r,dict(method='rank_no_crop',rank=r)
 N=fmpq_mat(K).rank()
 if not N:return 0,None
 # Keep search dimension small; prove chosen subpencil (not necessarily exact lower otherwise).
 for k in range(min(n,N),0,-1):
  for ids in combinations(range(n),k):
   M=np.asarray([K[i] for i in ids],dtype=object)
   for p in PR:
     A=np.asarray(M%p,dtype=np.int64);Z=(lines(k,p)@A)%p
     ok=True
     for z in Z:
       if nmod_mat(z.reshape(h,g).tolist(),p).rank()<=J:ok=False;break
     if ok:return k,dict(method='primitive_modular_projective',indices=list(ids),prime=p,rank_threshold=J,all_directions=len(Z))
 return 0,None
def safe(B,rr):
 if not B:return 0,None
 z=[x for U in B for x in U.entries()];den=lcm(*(int(x.denominator)for x in z));K=tuple(tuple(int(x*den)for x in U.entries())for U in B)
 return certify(K,B[0].ncols(),B[0].nrows(),rr)
def bound(AS,S,G,X,Y,r):
 B=[AS[k][1]*X for k in G];C=[(Y.transpose()*AS[k][2]).transpose() for k in G];W=[S[k]for k in G];m=len(G)
 if X.ncols()==r:
    R=rowbasis(fmpq_mat([[w*x for x in V.entries()]for w,V in zip(W,B,strict=True)]).transpose())
    k,cert=safe(linear(C,R),r);return k,dict(fixed='left',coef_rank=R.nrows(),pencil=cert)
 if Y.ncols()==r:
    R=rowbasis(fmpq_mat([[w*x for x in V.entries()]for w,V in zip(W,C,strict=True)]).transpose())
    k,cert=safe(linear(B,R),r);return k,dict(fixed='right',coef_rank=R.nrows(),pencil=cert)
 a,P0=safe(B,r);b,P1=safe(C,r);return max(0,a+b-m),dict(fixed=None,left=[a,P0],right=[b,P1])
def run(r):
 F=json.loads((p/'F151-EXTENDED-CUMULATIVE-PORTFOLIO-cap96.json').read_text())['results'];H=[z for z in F if z['actual_shape']==[12,84,78] and z['source']['ordinary_orientation']==0 and len(z['source']['cut'])==r];assert H;Z=H[0]['source'];q=tuple(Z['shape']);file=Z['source'];DB={z['file']:z for z in json.loads((ROOT/'.local/ref/renew/solven.json').read_text())['schemes']if z.get('file')};A=[tuple(C(V.tolist())for V in W)for W in outer_read(q,DB[file])];assert check_q(q,A);S=[next(x for x in U[0].entries()if x)for U in A];G0=Z.get('group_tags')or Z['groups'];idx=[i for i,G in enumerate(G0)if len(G)==1];T=[G0[i][0]for i in idx];d=q[2];t=time.perf_counter();P=table();L,X,LB=spaces([A[k][1]for k in T],d,d-r);R,Y,RB=spaces([A[k][2].transpose()for k in T],d,d-r);J=[];cuts=[]
 for W in H:
   a,b,lo,hi=W['params'];cuts.append([[P[tuple(sorted((a,b,k*lo+m*hi)))]for m in range(k+1)]for k in map(len,G0)])
 for i,x in enumerate(X):
   for j,y in enumerate(Y):
      if (y.transpose()*x).rank()<r:continue
      mask=LB[i]|RB[j];low=[];proof=[]
      for k,G in enumerate(G0):
         if len(G)==1:low.append(1-((mask>>idx.index(k))&1));continue
         k0,P0=bound(A,S,G,x,y,r);low.append(k0);proof.append(P0)
      values=[sum(T[k][v]for k,v in enumerate(low))for T in cuts]
      J.append(dict(left=i,right=j,ambient_dims=[x.ncols(),y.ncols()],low=low,prices=values,proof=proof))
 J.sort(key=lambda t:(t['prices'],t['left'],t['right']))
 out=dict(r=r,source=file,outer_exact=(q[0]*q[1]*q[2])**2,exact_ambient_pair_count=len(J),fixtures=[dict(shape=z['actual_shape'],after=z['rank'],floor=min(v['prices'][k]for v in J),exact_same_width_only=True,prior_lit=z['old'])for k,z in enumerate(H)],left_spans=[sha(mat(u,d))for u in L],right_spans=[sha(mat(u,d))for u in R],profile_floors=J,seconds=time.perf_counter()-t,scope='Rigorous lower on grouped catalogue-multiplication-price model with fixed grouping and given uniform A/B and named high/low widths; all GL_d(Q), no cross-group transfer. Actual singleton-zero set equals a represented saturated mask. Triple lower uses exact coefficient-row basis if one high side is fully fixed, otherwise Sylvester on two pencil ranks. Any rational coefficient ray in a chosen pencil reduces nonzero modulo p after clearing and making primitive. If every projective mod-p pencil matrix has rank greater than dim ambient minus required high rank, no rational coefficient ray can annihilate a high subspace. Not a tensor/global rank lower.')
 (p/f'F170a-R45-MODULAR-PENCIL-PRICE-FLOOR-r{r}.json').write_text(json.dumps(out,indent=2)+'\n');print({k:v if k not in ('left_spans','right_spans','profile_floors')else len(v)for k,v in out.items()},flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
