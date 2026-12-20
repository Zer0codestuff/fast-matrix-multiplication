"""Compress common fixed factors including their hidden channels before selecting fills."""
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat
from F299_stock_268_oblique_crop_completion import pull,boards,canonical,merge,apply,offer
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F68_block_channel_transfer_scout import check_q
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys

TARGET=(2,6,8)
def grouped(T,H,ax,g):
 b=3-ax-g;P=defaultdict(list);N=len(T[0][ax])
 for i,R in enumerate(T):
    if not any(R[g])or not any(R[b]):continue
    V,s=canonical(R[g]);P[V].append((i,s))
 L=[];R=[]
 for A,S in P.items():
    Y=fmpq_mat([T[i][b]for i,s in S]);I=ys(Y.transpose());Z=rows(Y,I);J=ys(Z);M=cols(Y,J)*cols(Z,J).inv();assert Y==M*Z
    W=fmpq_mat([[w*s for w in T[i][ax]+H[i]]for i,s in S]);U=M.transpose()*W
    for C,V in zip(Z.tolist(),U.tolist(),strict=True):
       if not any(V):continue
       a=[None]*3;a[g]=A;a[b]=C;a[ax]=V[:N];L.append(a);R.append(V[N:])
 return L,R
def rob(T,H,leg,rng,cap):
  n=len(T);N=len(T[0][leg]);R=fmpq_mat(H);d=R.rank()
  M=fmpq_mat([U[leg]for U in T]);e0=[i for i in range(n)if any(H[i])]
  if not d:return [],0
  # Only test dimension-compatible independent groups. Retarget every exact
  # solvable hidden state in the low-rank two-channel cases.
  unique={}
  for i in e0:
     x,s=canonical(H[i]);v=tuple(w/s for w in T[i][leg]);unique.setdefault((x,v),i)
  I=list(unique.values());t0=0;best=n;O=[];seen=set()
  choices=(combinations(I,d) if d<=3 else [])
  for J in choices:
    if t0>=cap:break
    P=rows(R,J);K=ys(P)
    if len(K)!=d:continue
    A=-cols(P,K).inv()*rows(M,J);V=cols(R,K)*A+M;t0+=1
    r=sum(any(U)for U in V.tolist())
    if r>best+2:continue
    best=min(best,r);X=[R0[:]for R0 in T]
    for i,W in enumerate(V.tolist()):X[i][leg]=W
    Q,m=merge(X)
    O.append((len(Q),Q,J,K,A,r))
  if d>3:
    for r0,(J,K),A in offer(T,H,leg,cap,rng.randrange(10**8))[:10]:
       X=apply(T,H,leg,((J,K),A));Q,m=merge(X);O.append((len(Q),Q,J,K,A,r0))
  return sorted(O,key=lambda r:r[0]),t0
def run(files,cap,frame_limit):
 tt=time.perf_counter();best=74;rec=[];stat=Counter();rng=Random(304)
 for f in files:
    q,T=get(f);Q,V=pack(q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(W)if w}for W in U))for U in T])
    for perm0 in permutations(range(3)):
      Q1=tuple(q[i]for i in perm0)
      dif=[x-y for x,y in zip(Q1,TARGET,strict=True)]
      if any(x<0 or x>2 for x in dif)or not any(dif)or sum(x>0 for x in dif)!=1:continue
      Q1,V1=permute((q,V),perm0);X=unpack(Q1,V1);ax=next(i for i,d in enumerate(dif)if d);n=len(X)
      for tag,(k,U,W,b,c) in enumerate(boards(X,Q1,ax,dif[ax])[:frame_limit]):
       Q,Y,H,G=pull(X,Q1,ax,dif[ax],U,W);assert Q==TARGET
       for leg,h in H.items():
        for g in range(3):
         if g==leg:continue
         L,R=grouped(Y,h,leg,g)
         d=fmpq_mat(R).rank()
         stat['layouts']+=1
         score=len(L)-d
         if score>77 and len(L)>79:continue
         out,m=rob(L,R,leg,rng,cap);stat['indexed exact fills']+=m
         if not out:continue
         r0,YY,I,K,C,n0=out[0]
         if r0>75:continue
         row=dict(source=f,orientation=perm0,axis=ax,cut=dif[ax],frame=tag,base_zeros=k,
            fill_leg=leg,group_leg=g,grouped_slots=len(L),hidden_rank=d,cancels=n0,
            active=r0,pivot_rows=list(I),pivot_columns=list(K),fill=[[str(w)for w in W]for W in C.tolist()],
            gauge=[[str(w)for w in W]for W in G.tolist()])
         rec.append(row)
         if r0<best:
            Z,V=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(X)if w}for X in U))for U in YY]);assert len(V)==r0 and check_q(Z,unpack(Z,V))
            name=p/f'2x6x8_m{r0}_Q_F304-grouped-ghost-fill.txt.gz';h0=put(name,Z,r0,iter(V));row.update(archive=name.name,raw_sha=h0);best=r0
            print('FOUND',r0,f,tag,leg,g,row,flush=True)
         if r0<=74 and not row.get('archive'):
            print('matched',r0,f,tag,leg,g,'grouped',len(L),'hidden',d,'indexed fills',m,time.perf_counter()-tt,flush=True)
       if tag%10==0:print('frame',f,tag,'best',best,time.perf_counter()-tt,flush=True)
       (p/f'F304-268-STOCK-GROUPED-HIDDEN-PROFILES-cap{cap}-frames{frame_limit}.json').write_text(json.dumps(dict(records=rec,best=best,stats=stat,seconds=time.perf_counter()-tt,scope='Common-factor rank compression of untouched legs is exact and commutes with the harmless one-leg physical ghost fill. Finite gauge catalogue and fill basis caps; no global claim.'),indent=2)+'\n')
if __name__=='__main__':run(sys.argv[3:],int(sys.argv[1]),int(sys.argv[2]))
