"""Scoped exact reduction scan of two public 3x3x6/40 decompositions."""
from fractions import Fraction as F
from collections import defaultdict,Counter
from itertools import product
from random import Random
from time import perf_counter
from pathlib import Path
import json,sys
from sympy import Matrix
from E48_outer_flag_gauges import read as outer_read
from edge_pair_collision_beam_open import canonical,delta,merge,exchanges,score
p=Path(__file__).resolve().parent
def native(outer):
 J=json.load(open(p/'E48-exact-outer-rational-gauge-masks.json'))[outer];Q=J['source']['shape'];assert tuple(sorted(Q))==(3,3,6)
 db=json.load(open(p.parents[2]/'.local/ref/renew/solven.json'))['schemes']
 S=next(t for t in db if t.get('file')==J['source']['file']);X=outer_read(Q,S)
 T=canonical((F(1),*(tuple(F(str(v))for v in A)for A in W))for W in X)
 assert not delta(T,[(F(1),*(tuple(int(z==h)for z in range(J[(k+1)%3]*J[k]))for k,h in enumerate((a*Q[1]+b,b*Q[2]+c,c*Q[0]+a))))for a,b,c in product(*map(range,Q))for J in [Q]])
 return Q,T,S['file']
def run(id0,w,d):
 Q,T,src=native(id0);rng=Random(139871+id0);B=[T];seen=set(B);stamp=perf_counter();orig=[]
 for j in range(3):
    K=[t[j+1]for t in T];a,b=(j+1)%3+1,(j+2)%3+1
    V=Matrix([[t[a][x]*t[b][y]for x,y in product(range(len(T[0][a])),range(len(T[0][b])))]for t in T]);r=V.rank()
    orig.append(dict(mode=j,shared=sum(q>1 for q in Counter(K).values()),pair_rank=r))
 print(src,orig,flush=True)
 O=[]
 for k in range(d):
    D=[];m=0
    for A in B:
       for U in exchanges(A,True):
          if U in seen:continue
          seen.add(U);m+=1;V=merge(U)
          if V is not None:
             assert not delta(T,V)
             S=dict(Q=Q,rank=len(V),term_data=[[str(w),*t]for w,*t in V],depth=k+1,source=src)
             (p/f'E80-3x3x6-outer{id0}-exact-flip.json').write_text(json.dumps(S,indent=2)+'\n');print({k:v for k,v in S.items()if k!='term_data'},flush=True);return
          D.append((score(U),rng.random(),U))
    D.sort(reverse=True);B=[v for _,_,v in D[:w]];G=dict(depth=k+1,generated=m,seen=len(seen),top=D[0][0]if D else None,secs=perf_counter()-stamp);O.append(G);print(G,flush=True)
    if not B:break
 (p/f'E80-3x3x6-outer{id0}-exact-flip.json').write_text(json.dumps(dict(source=src,rank=None,Q=Q,space=orig,scout=O),indent=2)+'\n')
if __name__=='__main__':run(*map(int,sys.argv[1:]))
