"""Generate verified compact exact pure-pair seeds by simultaneous partner flips."""
from binary425_D248_C4_pinned_compact_lift import compress_seed
from binary425_D247_compressed_pure_involution_SAT import act_case,app,replay
from itertools import product
from pathlib import Path
from collections import Counter
import random,json,sys
def canonical(S,G):
 H=lambda a:tuple(app(X,x)for X,x in zip(G,a))
 C=sorted({min(a,H(a))for a in S})
 if len(C)*2!=len(S)or any(a==H(a)or not all(a)for a in S):return None
 return tuple(C)
def moves(S,G):
 H=lambda a:tuple(app(X,x)for X,x in zip(G,a))
 A=tuple(x for a in S for x in (a,H(a)))
 for j in range(len(A)):
  for k in range(j+1,len(A)):
   for p in range(3):
    if A[j][p]!=A[k][p]:continue
    for rev in range(2):
     x,y=(j,k)if not rev else(k,j);u=(p+1)%3;v=(p+2)%3
     B=[list(a)for a in A]
     B[x][u]^=B[y][u];B[y][v]^=B[x][v]
     if (x^1)!=y:
      x^=1;y^=1;B[x][u]^=B[y][u];B[y][v]^=B[x][v]
     C=tuple(map(tuple,B))
     F=canonical(C,G)
     if F is not None and (x^1)!=y:
      yield F
     elif F is not None:
      U=set(C)
      if all(H(a)in U for a in C):yield F
def run(c,J,cap,depth,random_count):
 n,D,G,target,odd,X=act_case(c,J)
 S=tuple(tuple(a)for a in compress_seed(c,J,0));S=canonical([x for a in S for x in(a,tuple(app(X,y)for X,y in zip(G,a)))],G)
 H=lambda a:tuple(app(X,x)for X,x in zip(G,a))
 seen={S};front=[S];rng=random.Random(243917+c+J)
 Q=[];tables=set();projections=set();I=0;generation=0
 for d in range(depth+1):
  front2=[]
  for S in front:
   assert replay(n,D,[x for a in S for x in (a,H(a))],target)
   # Compress matched A/B arrangements exactly; retain one best W realization each.
   pack=tuple(sorted((min(a[:2],H(a)[:2]))for a in S))
   if pack not in projections:
    projections.add(pack);score=sum(x.bit_count()for a in S for x in a);Q.append((score,d,S))
   C=list(set(moves(S,G)));rng.shuffle(C)
   I+=len(C)
   for T in C[:random_count]:
    if T not in seen:
     seen.add(T);front2.append(T)
  print('layer',d,'front',len(front),'seen',len(seen),'unique A/B',len(projections),flush=True)
  rng.shuffle(front2);front=front2[:cap]
  if not front:break
 Q.sort();f=Path(f'binary425-D251-compact-case{c}-inner{J}-equivariant-pool.json')
 f.write_text(json.dumps(dict(shape=[2,2,n],c=c,inner=J,seed_count=len(Q),seeds=Q,frontier_size=len(front),probed=I),separators=(',',':'))+'\n')
 print('SUMMARY',len(Q),I,flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
