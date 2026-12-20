"""Both hidden sides, paired-factor compression of the exact rank-one ghost correction."""
from collections import defaultdict, Counter
from itertools import product,combinations
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge,offer,apply
from F304_stock_cropped_grouped_channels_before_fill import grouped,rob
from F258_stock_arithmetic_exact_beam import get
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys
def run(source,nframes,perv):
 tt=time.perf_counter();q,R=get(source);assert q==(2,7,8);q,Z=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in U))for U in R]);T=unpack(q,Z)
 G=boards(T,q,1,1)[:nframes];best=74;all_best=1000;R=[];stats=Counter();rng=Random(306)
 menu=[fmpq(r)for r in (-2,-1,1,2)]
 def fpack(U):
    return [(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(V)if w}for V in X))for X in U if all(any(V)for V in X)]
 for j,(k,X,Y,b,c) in enumerate(G):
    Q,W,H,G0=pull(T,q,1,1,X,Y);assert Q==(2,6,8);n=len(W);C=[R[2]for R in W];As=[R[0]for R in W];h0=H[0];h1=H[1]
    pool={(fmpq(1),fmpq(0)),(fmpq(0),fmpq(1)),(fmpq(1),fmpq(1)),(fmpq(1),fmpq(-1))}
    PP=defaultdict(list)
    for i,(A,B,C0) in enumerate(W):
       if any(A):
          L0,s=canonical(A);PP[L0].append((i,s))
       a,b=h0[i]
       if a or b:pool.add(canonical((b,-a))[0])
    for L0 in PP.values():
       for (i,s),(j0,t)in combinations(L0,2):
          a,b=[u/s-v/t for u,v in zip(h0[i],h0[j0],strict=True)]
          if a or b:pool.add(canonical((b,-a))[0])
    print('frame',j,'dirs',len(pool),'pure zeros',k,time.perf_counter()-tt,flush=True)
    for v in pool:
       c0=[sum(x*y for x,y in zip(v,R,strict=True))for R in h0];cands={tuple(fmpq(0)for _ in range(12))}
       live=[i for i in range(n)if c0[i] and any(As[i])]
       for i in live:cands.add(tuple(-w/c0[i]for w in As[i]))
       J0=[i for i in range(n)if any(As[i])and (c0[i] or sum(bool(w)for w in As[i])<=3)]
       for i,l in combinations(J0,2):
          if not c0[i] and not c0[l]:continue
          if sum(bool(w)for w in As[i])>5 and sum(bool(w)for w in As[l])>5:continue
          for m in menu:
             w=c0[i]-m*c0[l]
             if w:cands.add(tuple((m*y-x)/w for x,y in zip(As[i],As[l],strict=True)))
       score=[]
       # Cheap atlas: coalesce A rays, count rank at most min(#C rays, #slots).
       for F in cands:
          Z=[[x+t*y for x,y in zip(U,F,strict=True)]for U,t in zip(As,c0,strict=True)]
          K=defaultdict(set)
          for i,R0 in enumerate(Z):
             if any(R0)and any(C[i]):K[canonical(R0)[0]].add(canonical(C[i])[0])
          value=sum(len(U)for U in K.values());score.append((value,F,Z))
       score.sort(key=lambda t:(t[0],sum(bool(w)for w in t[1])))
       for value,F,A0 in score[:perv]:
          U0=[[X0[:],W[i][1][:],C[i][:]]for i,X0 in enumerate(A0)];HB=[row[:]for row in h1]
          if any(F):
            for l in range(8):
               C0=[-v[i]if j0==l else fmpq(0)for j0,i in product(range(8),range(2))]
               U0.append([F,[fmpq(0)]*48,C0]);HB.append([fmpq(int(j0==l))for j0 in range(8)])
          P,V=grouped(U0,HB,1,0);d=fmpq_mat(V).rank()
          # Very large pools cannot give a competitive result by independent fills
          # in this scout. This cutoff is not a proof of impossibility.
          if len(P)-d>77:continue
          out,m=rob(P,V,1,rng,40);stats['evaluated group layouts']+=1
          if not out:continue
          rank,U,I,J,D,active=out[0]
          if rank<all_best:
             all_best=rank;print('best',rank,'frame',j,'dir',tuple(map(str,v)),'grouped',len(P),'hidden',d,'count candidates',len(cands),time.perf_counter()-tt,flush=True)
          if rank>74:continue
          row=dict(rank=rank,source=source,frame=j,rank_one_A_dir=[str(w)for w in v],rank_one_A_form=[str(w)for w in F],grouped_slots=len(P),hidden_rank=d,
                   ghost_B_pivots=[list(I),list(J)],ghost_B_fill=[[str(w)for w in R]for R in D.tolist()],gauge=[[str(w)for w in R]for R in G0.tolist()])
          R.append(row)
          if rank<best:
             Q0,V0=pack(Q,fpack(U));assert len(V0)==rank and check_q(Q0,unpack(Q0,V0))
             f=p/f'2x6x8_m{rank}_Q_F306-bilateral-ghost.txt.gz';h0=put(f,Q0,rank,iter(V0));row.update(archive=f.name,raw_sha=h0);best=rank
             print('FOUND',rank,row,flush=True)
    (p/f'F306-ORLY85-EXACT-BILATERAL-GHOST-{nframes}-{perv}.json').write_text(json.dumps(dict(records=R,best=best,best_constructed=all_best,stats=stats,seconds=time.perf_counter()-tt,scope='Bilateral hidden completion with rank-one A ghost, explicit bilinear correction grouped before B fill, finite coefficient and gauge search. Exact validation for any sub74; no lower bound.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]))
