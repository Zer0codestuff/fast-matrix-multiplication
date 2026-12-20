"""Both independent A/C ghost fills with B supported in the exact retained corner."""
from F318_double_axis_crop_full_B_border_completion import frame,put_exact
from F299_stock_268_oblique_crop_completion import canonical,merge,offer,apply
from F304_stock_cropped_grouped_channels_before_fill import grouped,rob
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F175_r45_independent_receiver_atlas import p
from fractions import Fraction
from itertools import product,combinations
from random import Random
from collections import Counter
from flint import fmpq,fmpq_mat
import sys,time,json
def raw_group_slots(W,H,leg):
    L,V=grouped(W,H,leg,1)
    return len(L)-fmpq_mat(V).rank(),len(L),L,V
def run(name,n,limit,cap):
  t0=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({j:Fraction(str(w))for j,w in enumerate(V)if w}for V in W))for W in T]);X=unpack(q,U)
  assert q==(2,7,9)
  AA=frame(X,q,1,1,n);CC=frame(X,q,2,1,n);Q=(2,6,8);seen=set();rng=Random(326);rbest=1000;R=[]
  aL=list(product(range(2),range(6)));aH=list(product(range(2),[6]));cL=list(product(range(8),range(2)));cH=list(product([8],range(2)));bL=list(product(range(6),range(8)))
  def clip(M,Y):return [M[i,j]for i,j in Y]
  G={i:[(clip(U[0]*g,aL),clip(U[0]*g,aH),h*U[1])for U in X] for i,g,h,x in AA}
  H={j:[(clip(h*U[2],cL),clip(h*U[2],cH),g)for U in X] for j,g,h,x in CC}
  base=[]
  for i,j in product(G,H):
     L=[];A=[];C=[]
     for (a0,a1,B),(c0,c1,g)in zip(G[i],H[j],strict=True):
        B0=clip(B*g,bL)
        if not any(B0):continue
        L.append([a0,B0,c0]);A.append(a1);C.append(c1)
     n0=len(merge(L)[0]);base.append((n0,i,j,L,A,C))
  base.sort(key=lambda t:t[:3]);print('best pure corner',[(n,i,j)for n,i,j,_,_,_ in base[:24]],time.perf_counter()-t0,flush=True)
  stats=Counter()
  for r0,i,j,L,A,C in base[:limit]:
     for k,X,Y in [(0,A,C),(2,C,A)]:
      l=2-k;Mat=fmpq_mat(X);I=ys(Mat);M=cols(Mat,I);N=fmpq_mat([W[k]for W in L]);q0=len(I)
      f0=[(0,None,None),*offer(L,X,k,cap,rng.randrange(10**8))];score=[];seen=set()
      for z,P,D in f0:
         W=L if D is None else apply(L,X,k,(P,D))
         key=tuple(tuple(V[k])for V in W)
         if key in seen:continue
         seen.add(key)
         t1,t2,V0,H0=raw_group_slots(W,Y,l);score.append((t1,t2,z,P,D,V0,H0))
      score.sort(key=lambda T:T[:3])
      for t1,t2,z,P,D,V0,H0 in score[:9]:
         options,m=rob(V0,H0,l,rng,min(cap,300));stats['second fills']+=m;stats['layouts']+=1
         if not options:continue
         z0,W0,J,K,U0,r1=options[0]
         if z0>rbest:continue
         rec=dict(rank=z0,frames=[i,j],initial_pure=r0,first_leg=k,first_pivots=P,first_fill=None if D is None else [[str(x)for x in U]for U in D.tolist()],
            second_pivots=[list(J),list(K)],second_group_fill=[[str(x)for x in U]for U in U0.tolist()],
            gauges=[[[str(x)for x in U]for U in M.tolist()]for M in [AA[i][1],CC[j][1]]])
         print('best',z0,'frames',i,j,'first',k,'pure',r0,'group slots',t2,'post group hidden-rank lower heuristic',t1,time.perf_counter()-t0,flush=True)
         if z0<rbest:
            file=f'2x6x8_m{z0}_Q_F326-opposite-A-C-border-fills.txt.gz';rec.update(file=file,sha=put_exact(Q,W0,file));rbest=z0
         R.append(rec)
      (p/f'F326-DOUBLE-CROP-INDEPENDENT-A-C-FILLS-{n}-{limit}-{cap}.json').write_text(json.dumps(dict(source=name,best=rbest,stats=stats,records=R,seconds=time.perf_counter()-t0,scope='B is supported entirely on retained k×n corner. Both A hidden k and C hidden n directions can be arbitrary simultaneously; projected trace independent. Group compression with exact second ghost fill. Finite gauges/pivots only.'),indent=2)+'\n')
  print('complete',rbest,stats,time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
