"""Benign finite-field matrix multiplication: exact reduction of pinned even LITA chart and factor coincidences."""
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
from fractions import Fraction
import json,sys,time
from flint import nmod_mat
from F04_materialize_grouped_outer import from_file
from F84_multileg_convex_group_atlas import choose,bits
p=Path(__file__).parent

def run(n,primes):
 J=json.loads((p/f'F88-LITA-{n}-EXACT-COMMON-FACTOR-RESTRICTIONS.json').read_text());q,T=from_file(p/J['source'],(n,)*3);R=len(T);V=[]
 for pp in primes:
  if any(w.denominator%pp==0 for w,X in T):print(n,pp,'pole',flush=True);continue
  tm=time.perf_counter();G=[{}for _ in range(3)];P=[[]for _ in range(3)];Z=[];drop=[]
  def vector(j,X):
      Q0=tuple((a,b%pp)for a,b in X if b%pp);assert Q0
      q=Q0[0][1];z=pow(q,-1,pp);W=tuple((a,b*z%pp)for a,b in Q0)
      d=G[j].get(W)
      if d is None:d=len(P[j]);G[j][W]=d;P[j].append(W)
      return q,d
  for i,(w,U) in enumerate(T):
     a=w.numerator*pow(w.denominator,-1,pp)%pp
     if not a:drop.append(i);continue
     X=[]
     for j,S in enumerate(U):
         q,d=vector(j,S);X.append(d);a=a*q%pp
     Z.append((i,a,tuple(X)))
  start=len(Z);log=[];phase=[]
  for _ in range(8):
     last=len(Z)
     for j in range(3):
        u,v=(j+1)%3,(j+2)%3;L=defaultdict(list)
        for i,z,A in Z:L[(A[u],A[v])].append((i,z,A))
        M=[];changes=[]
        for (h,k),Y in L.items():
           if len(Y)==1:M.extend(Y);continue
           Q2=defaultdict(int)
           for i,w,X in Y:
               for a,b in P[j][X[j]]:Q2[a]=(Q2[a]+w*b)%pp
           W=sorted((i,w)for i,w in Q2.items()if w);changes.append(tuple(i for i,w,A in Y))
           if W:
               s,g=vector(j,W);M.append((Y[0][0],s,tuple(g if a==j else h if a==u else k for a in range(3))))
        if changes:log.append(dict(passes=[_,j],merges=changes));Z=M
     if len(Z)==last:break
  L=defaultdict(list)
  for z,(i,w,U) in enumerate(Z):
     for j,k in enumerate(U):L[j,k].append(z)
  O=[(sum(1<<int(i)for i in g),j)for (j,k),g in L.items()if len(g)>1]
  count=[Counter(map(len,[g for (j0,k),g in L.items()if j==j0]))for j in range(3)]
  dyad=[]
  for (j,k),g in L.items():
     if len(g)<3:continue
     u,v=(j+1)%3,(j+2)%3;P0=[Z[i]for i in g];A=sorted({a for i,w,j0 in P0 for a,z in P[u][j0[u]]});B=sorted({a for i,w,j0 in P0 for a,z in P[v][j0[v]]});ia={x:j for j,x in enumerate(A)};ib={x:j for j,x in enumerate(B)};M=nmod_mat(len(A),len(B),pp)
     for i,w,j0 in P0:
        for a,x in P[u][j0[u]]:
           for b,y in P[v][j0[v]]:M[ia[a],ib[b]]=(int(M[ia[a],ib[b]])+w*x*y)%pp
     r=M.rank()
     if r<len(g):dyad.append((j,[P0[x][0]for x in range(len(P0))],r))
  R0=dict(n=n,field=pp,removed_zero_weights=len(drop),remaining_after_zero=start,remaining_after_pair_merges=len(Z),shared_factor_hist=count,dyad_local=dyad,seconds=time.perf_counter()-tm,zero_ids=drop,merges=log);V.append(R0);print({k:v if k not in ('merges','zero_ids')else len(v)for k,v in R0.items()},flush=True);(p/f'F103-EVEN-LITA-{n}-FINITE-FIELD-ATLAS.json').write_text(json.dumps(V,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1]),list(map(int,sys.argv[2:])))
