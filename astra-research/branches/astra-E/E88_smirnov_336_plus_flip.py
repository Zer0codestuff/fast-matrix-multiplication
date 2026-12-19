"""One-rank-up plus transition and exact multi-step flip exploration."""
import json,sys,time
from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from random import Random
from E80_smirnov_336_exact_flip import native
from edge_pair_collision_beam_open import canonical,delta,merge,exchanges,score,line,plus,norm
P=Path(__file__).parent
def run(width,depth):
  Q,T,src=native(22);B=[];S={T};place=set();tm=time.perf_counter();rg=Random(37707)
  J=json.loads((P/'E83-smirnov-336-exact-short-circuits.json').read_text())
  for j,C in enumerate(J['circuits'],1):
     for i,h,k in (v for v in C if len(v)==3):
        for i0,h0,k0 in ((i,h,k),(h,i,k),(k,i,h)):
           w=[list(T[i0]),list(T[i0])]
           u,v=T[i0][j],T[h0][j];l=line(u,v,T[k0][j]);assert l is not None
           w[0][j]=plus(u,v,F(1),l)
           w[1][j]=plus(v,v,-l,F(0))
           W=canonical(w)
           assert W[0][j] in (T[h0][j],T[k0][j]) and W[1][j]in (T[h0][j],T[k0][j])
           X=tuple(sorted([*T[:i0],*T[i0+1:],*W]))
           if X in S:continue
           S.add(X);B.append(X);place.add(X)
  print('initial two-collision split states',len(B),flush=True)
  assert all(len(W)==41 and not delta(T,W)for W in B)
  count=[0,0,0];result=[]
  best=41
  for d in range(depth):
     V=[];found=[]
     for K in B:
        for U in exchanges(K,True):
           if U in S:continue
           S.add(U)
           W=U
           while (X:=merge(W))is not None:W=X
           if len(W)<40:
             assert not delta(T,W)
             (P/'E88-SMIRNOV-RANK39-EXACT.json').write_text(json.dumps(dict(source=src,rank=len(W),Q=Q,terms=[[str(w),*v]for w,*v in W],depth=d+1),indent=2)+'\n')
             print('EXACT',len(W),d+1,flush=True);return
           if len(W)==40 and W!=T and W not in place:
             assert not delta(T,W);found.append(W);place.add(W)
           if len(W)<len(U):continue
           V.append((score(U),rg.random(),U))
     V.sort(reverse=True);B=found+[u for _,__,u in V[:width]]
     z=dict(depth=d+1,unique=len(S),kept=len(B),distinct_rank40=len(place)-144 if len(place)>=144 else 0,new_rank40=len(found),seconds=time.perf_counter()-tm)
     result.append(z);print(z,flush=True)
     (P/'E88-SMIRNOV-plus-flip-scout.json').write_text(json.dumps(result,indent=2)+'\n')
     if not B:break
if __name__=='__main__':run(*map(int,sys.argv[1:]))
