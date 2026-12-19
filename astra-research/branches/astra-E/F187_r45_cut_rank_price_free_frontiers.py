"""Price-independent simultaneous singleton/triple rank lower over rational paired cut spaces."""
from collections import Counter
import json,time,sys
from functools import lru_cache
from math import lcm
import numpy as np
from flint import nmod_mat
from F123_r45_exact_singleton_atlas import spaces
from F120_exact_singleton_kill_cover import matrix
from F33_p7_pencil_atlas import C
from F68_block_channel_transfer_scout import check_q
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F175_r45_independent_receiver_atlas import p
from F153a_two_level_width_price_floors import spaces_p,mod,count

Y0=[0,8,14,20,26,31,37,45]
def run(ranks):
 J=json.loads((p/'F119-GAUGE-AWARE-MATCHED-PORTFOLIO-cap96.json').read_text())['results'][0];X=J['source'];Q=tuple(X['shape']);assert Q==(2,4,7)and X['ordinary_orientation']==0;File=X['source']
 S0=next(z for z in json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']if z.get('file')==File);T0=outer_read(Q,S0);T=[tuple(C(V.tolist())for V in U)for U in T0];assert check_q(Q,T)
 G=X['group_tags'];I=[i for g in G if len(g)==1 for i in g];MG=[g for g in G if len(g)==3];assert len(I)==27 and len(MG)==6
 S=[next(w for w in A[0].entries()if w)for A in T];OUT=[];t=time.perf_counter()
 for r in ranks:
    L,X,Lm=spaces([T[i][1] for i in I],7,7-r);R,Y,Rm=spaces([T[i][2].transpose() for i in I],7,7-r)
    pmin={};V=[];ct=Counter()
    @lru_cache(None)
    def planes(prime,side,i):
      M=(X if not side else Y)[i];n=M.ncols();cases=count(n,r,prime)
      if cases>3000:return None
      L0=[]
      for g in MG:
         U=[S[k]*(T[k][1]*M) if not side else T[k][2].transpose()*M for k in g]
         den=lcm(*(int(x.denominator)for W in U for x in W.entries()))
         L0.append(np.stack([mod(W,prime,den)for W in U]))
      V={}
      for E in spaces_p(n,r,prime):
        z=[]
        for A in L0:
           m=len(A);B=(A@E.T)%prime;C,rr=nmod_mat(B.reshape(m,-1).T.tolist(),prime).rref()
           z.append(tuple(tuple(int(C[i,j])for j in range(m))for i in range(rr)))
        V.setdefault(tuple(z),E.tolist())
      return V
    @lru_cache(None)
    def rr(prime,a,b):
      if not a or not b:return 0
      return (nmod_mat([list(t)for t in a],prime)*nmod_mat([list(t)for t in b],prime).transpose()).rank()
    for i,x in enumerate(X):
     for j,y in enumerate(Y):
      if (y.transpose()*x).rank()<r:continue
      s=27-(Lm[i]|Rm[j]).bit_count();lo=max(0,Y0[r]-s);h=lo;ev=[]
      if min(18,pmin.get(s,19))==h:
        ct['already Yang']+=1;continue
      if x.ncols()==y.ncols()==r:
         h=sum(V.rank()for V in matrix(T,x,y.transpose(),MG,S));assert h>=lo
         ev=[['exact',h]]
      else:
        for prime in (2,3,5,7):
          A=planes(prime,0,i);B=planes(prime,1,j)
          if A is None or B is None or len(A)*len(B)>100000:continue
          z=min(sum(rr(prime,a0,b0)for a0,b0 in zip(a,b,strict=True)) for a in A for b in B);ev.append([prime,z,len(A),len(B)])
          h=max(h,z)
      pmin[s]=min(h,pmin.get(s,19));ct['pairs']+=1
      if h>lo:ct['improved pairs']+=1
      V.append([i,j,s,h,lo,ev])
    a=dict(rank_r=r,left_spans=len(L),right_spans=len(R),min_triple_sum_by_exact_singleton_count=pmin,physical_rank_subtotal_floor=min(a+b for a,b in pmin.items()),stats=ct,evidence=V,runtime=time.perf_counter()-t)
    OUT.append(a);(p/'F187-R45-CUT-RANK-PRICE-FREE-FRONTIERS.json').write_text(json.dumps(dict(source=File,outer_Brent=3136,results=OUT,scope='Rigorous price-independent lower of raw multi-term sum ranks vs exactly realized singleton count at a single paired flag width. Reduction of independently primitive rational planes; no pairing assumption modulo primes. Scope restricted to pinned grouping, not true MM rank.'),indent=2)+chr(10));print({k:v for k,v in a.items()if k!='evidence'},flush=True)
if __name__=='__main__':run(list(map(int,sys.argv[1:])))
