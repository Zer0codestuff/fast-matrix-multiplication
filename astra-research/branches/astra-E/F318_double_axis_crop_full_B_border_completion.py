"""Simultaneous k/n crop; any B fill on the joint border leaves projected MM unchanged."""
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge,offer,apply
from F304_stock_cropped_grouped_channels_before_fill import grouped,rob
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
from fractions import Fraction
from itertools import product
from random import Random
from collections import Counter
from flint import fmpq,fmpq_mat
import sys,time,json
def frame(X,q,ax,l,n):
    L=[]
    for t,(k,U,V,a,b) in enumerate(boards(X,q,ax,l)[:n]):
       Q,Y,H,G=pull(X,q,ax,l,U,V);L.append((t,G,G.inv(),(a,b)))
    return L
def put_exact(Q,Z,name):
    Q,V=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in W))for W in Z]);assert len(V)==len(Z) and check_q(Q,unpack(Q,V))
    return put(p/name,Q,len(V),iter(V))
def run(name,n,limit,cap):
  t0=time.perf_counter();q,T=get(name);q,U=pack(q,[(Fraction(1),tuple({j:Fraction(str(w))for j,w in enumerate(V)if w}for V in W))for W in T]);X=unpack(q,U)
  assert q[0]==2 and q[1]>6 and q[2]>8
  A=frame(X,q,1,q[1]-6,n);D=frame(X,q,2,q[2]-8,n)
  Q=(2,6,8);Z0=[]
  aL=[(i,j)for i,j in product(range(2),range(6))];bL=[(i,j)for i,j in product(range(6),range(8))];cL=[(i,j)for i,j in product(range(8),range(2))]
  bH=[(i,j)for i,j in product(range(q[1]),range(q[2]))if i>=6 or j>=8]
  def clip(M,Y):return [M[i,j]for i,j in Y]
  G={i:[(clip(U[0]*g,aL),h*U[1])for U in X] for i,g,h,x in A}
  H={j:[(clip(h*U[2],cL),g)for U in X] for j,g,h,x in D}
  O=[];seen=set();rng=Random(318);cont=Counter();rbest=1000;R=[]
  for i,j in product(G,H):
     L=[];V=[]
     for (a0,B),(c0,g)in zip(G[i],H[j],strict=True):
        if not any(a0)or not any(c0):continue
        B0=B*g;L.append([a0,clip(B0,bL),c0]);V.append(clip(B0,bH))
     for z in [0,2]:
         L0,V0=grouped(L,V,1,z);key=(len(L0),fmpq_mat(V0).rank())
         cont[key]+=1;O.append((key[0]-key[1],key[0],i,j,z,L0,V0))
  O.sort(key=lambda t:t[:5]);print('before fill',[(x,y,i,j,z)for x,y,i,j,z,L,V in O[:30]],time.perf_counter()-t0,flush=True)
  for bound,nslots,i,j,z,L,V in O:
      h0=fmpq_mat(V)
      sig=tuple((tuple(U[0]),tuple(U[1]),tuple(U[2]),tuple(a))for U,a in zip(L,V,strict=True))
      if sig in seen:continue
      seen.add(sig)
      if len(seen)>limit:break
      Z,k=rob(L,V,1,rng,cap)
      if not Z:continue
      v,R0,I,K,P,w=Z[0]
      if v>rbest:continue
      rec=dict(rank=v,frames=[i,j],group_leg=z,grouped_slots=nslots,hidden_rank=h0.rank(),pivots=[list(I),list(K)],completion=[[str(x)for x in U]for U in P.tolist()],
         gauges=[[[str(x)for x in U]for U in M.tolist()]for M in [A[i][1],D[j][1]]])
      print('best',v,'frames',i,j,'g',z,'bound',bound,'slots',nslots,'hidden',h0.rank(),'tested',len(seen),time.perf_counter()-t0,flush=True)
      if v<rbest:
         file=f'2x6x8_m{v}_Q_F318-double-axis-ghost-B.txt.gz';rec.update(file=file,sha=put_exact(Q,R0,file));rbest=v
      R.append(rec)
      (p/f'F318-DOUBLE-CROP-JOINT-B-GHOST-{n}-{limit}-{cap}.json').write_text(json.dumps(dict(source=name,best=rbest,screen=[(list(x),v)for x,v in cont.items()],tested=len(seen),records=R,seconds=time.perf_counter()-t0,scope='Two-axis crop, arbitrary one-leg B fill on simultaneous missing k rows/n columns, fixed-factor grouping before fill, rational candidate menu. All new best expansions explicitly rechecked.'),indent=2)+'\n')
  print('complete',rbest,len(seen),time.perf_counter()-t0,flush=True)
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]))
