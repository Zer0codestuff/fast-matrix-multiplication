"""Exploit compatible raw-factor linear circuits before solving harmless hidden-row fills."""
from pathlib import Path
from itertools import product,combinations,permutations
from collections import defaultdict,Counter
from fractions import Fraction
from random import Random
from flint import fmpq,fmpq_mat,nmod_mat
from F299_stock_268_oblique_crop_completion import source_list,pull,boards,canonical,merge,apply
from F258_stock_arithmetic_exact_beam import get
from F40_cross_group_rank_substitution import cols,rows,ys
from F176_full_tensor_nine_columns_cross_group import unpack
from compose_E20_exact_rectangular import pack,permute
from F68_block_channel_transfer_scout import check_q
from F207_reconstruct_exact_nonlinear_rank63_curves import rational_mod,pv,cols0
from F04_materialize_grouped_outer import put
from F175_r45_independent_receiver_atlas import p
import json,time,sys

def circuits(L,trips):
  n=len(L);N=len(L[0]);Q={}
  md=lambda x:rational_mod(x,65521)
  cv=[[md(x)for x in U]for U in L]
  def key(U):
     a=next((x for x in U if x),None)
     if a is None:return None
     inv=pow(a,-1,65521)
     return tuple(x*inv%65521 for x in U)
  for i,U in enumerate(cv):Q.setdefault(key(U),[]).append((i,))
  menu={tuple(sorted({i for K in L for i in K}))for L in Q.values()if len(L)>1}
  kinds=Counter();kind=tuple(map(fmpq,('-3','-2','-1','-1/2','-1/3','1/3','1/2','1','2','3')))
  for i,j in combinations(range(n),2):
     x,y=cv[i],cv[j]
     for u in kind:
        s=md(u);Z=key(tuple((a+s*b)%65521 for a,b in zip(x,y,strict=True)))
        if Z is None:continue
        L0=Q.get(Z)
        if L0:
           for I in L0:menu.add(tuple(sorted({i,j,*I})))
        if L0 is None:Q[Z]=[(i,j)]
        elif (i,j)not in L0:L0.append((i,j))
  X=fmpq_mat(L);W=[]
  for I in sorted(menu,key=lambda L:(len(L),L)):
     if len(I)<2 or len(I)>4:continue
     Y=rows(X,I);r=Y.rank()
     if r==len(I)-1:W.append(I);kinds[len(I)]+=1
  if trips:
     K0=[sum(1<<j for j,x in enumerate(U)if x)for U in L];Y=defaultdict(list)
     for i,a in enumerate(K0):Y[a].append(i)
     for group in Y.values():
        for I in combinations(group,3):
           if I not in menu and rows(X,I).rank()==2:W.append(I);kinds[3]+=1
  return W,kinds
def search(name,cut,top,trips,seed):
  tt=time.perf_counter();q,T=get(name);Z=[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(U)if w}for U in R))for R in T]
  q,Z=pack(q,Z);Q0=(2,6,8);q,Z=permute((q,Z),next(v for v in permutations(range(3))if all(0<=q[i]-t<=cut for i,t in zip(v,Q0,strict=True))))
  ax=next(i for i in range(3)if q[i]>Q0[i]);assert sum(a-b for a,b in zip(q,Q0,strict=True))==q[ax]-Q0[ax]
  other=(ax-1)%3;rr=q[ax]-Q0[ax];raw=unpack(q,Z)
  G=boards(raw,q,ax,rr,top or 200);gm=G[:top]if top else G
  C={};kinds={}
  for leg in (ax,other):
     C[leg],kinds[leg]=circuits([R[leg].entries()for R in raw],trips)
  print('source',name,'dual frames',len(gm),'circuits',kinds,time.perf_counter()-tt,flush=True)
  stats=Counter();R=[];best=74;best_any=1000;rng=Random(seed);seen=set()
  for g,(kill,U,V,b,c) in enumerate(gm):
     Q,T,H,G0=pull(raw,q,ax,rr,U,V);assert Q==Q0
     for leg,hide in H.items():
       other=[j for j in range(3)if j!=leg];L0=[i for i,R0 in enumerate(T)if all(any(R0[j])for j in other)];alive=set(L0)
       E0=[i for i in L0 if any(hide[i])];M=fmpq_mat(hide)
       rH=rows(M,E0).rank();extras=sum(not any(T[i][leg])and not any(hide[i])for i in L0);deaths=len(T)-len(L0)+extras
       walls=[J for J in C[leg]if all(i in alive for i in J) and rows(M,J).rank()==len(J)-1]
       stats['circuit-aware valid options']+=len(walls)
       W0=[J for J in walls]
       for a,b in combinations(walls[:64],2):
          F=tuple(sorted(set(a)|set(b)))
          if len(F)-rows(M,F).rank()<2:continue
          if rows(M,F).rank()!=fmpq_mat([hide[i]+T[i][leg]for i in F]).rank():continue
          W0.append(F)
       W=[(),*W0]
       for z,J in enumerate(W):
          # Only evaluate maximum-projected-rank completions for this seed circuit.
          for r in range(3 if J else 8):
             E=E0[:];rng.shuffle(E)
             P=list(J)+[i for i in E if i not in J]
             I=tuple(P[i]for i in ys(rows(M,P).transpose()))
             assert len(I)==rH
             tag=(g,leg,tuple(sorted(I)))
             if tag in seen:continue
             seen.add(tag);stats['checked completions']+=1
             C1=rows(M,I);Z=ys(C1);L=-cols(C1,Z).inv()*fmpq_mat([T[i][leg]for i in I])
             O=apply(T,hide,leg,((I,Z),L));L0,pre=merge(O);rank=len(L0)
             r0=dict(axis=ax,crop=rr,completion_leg=leg,starts=J,gauge=[[str(x)for x in a]for a in G0.tolist()],source=name,frame=g,crop_zeros=kill,
                completed_raw=pre,rank=rank,pivots=[I,Z],fill=[[str(x)for x in a]for a in L.tolist()])
             if rank<best_any:best_any=rank;print('best',rank,g,leg,'basis',I,'seed',J,'deaths/rH',deaths,rH,time.perf_counter()-tt,flush=True)
             if rank<best:
                Q1,U=pack(Q,[(Fraction(1),tuple({i:Fraction(str(w))for i,w in enumerate(A)if w}for A in V))for V in L0]);assert len(U)==rank and check_q(Q1,unpack(Q1,U))
                fn=p/f'2x6x8_m{rank}_Q_F301-circuit-completed.txt.gz';h0=put(fn,Q1,rank,iter(U));best=rank;r0.update(archive=fn.name,raw_sha=h0);print('FOUND',rank,g,leg,J,fn.name,flush=True)
             if rank<=74:R.append(r0)
       if g%10==0:print('frame',g,'axis',leg,'feasible circuits',len(walls),'rH',rH,'implicit deaths',deaths,'elapsed',time.perf_counter()-tt,flush=True)
     (p/f'F301-{Path(name).stem}-OBLIQUE-CIRCUIT-COMPLETION-{top}.json').write_text(json.dumps(dict(records=R,source=name,frames=len(gm),circuit_histogram=kinds,best_verified=best,best_constructed=best_any,stats=stats,seconds=time.perf_counter()-tt,scope='Finite exact 3/4-term circuit triggers and pairwise consistent unions, followed by harmless fill and exact pair rebase; no rank lower or global completeness.'),indent=2)+'\n')
if __name__=='__main__':search(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),int(sys.argv[4]),int(sys.argv[5]))
