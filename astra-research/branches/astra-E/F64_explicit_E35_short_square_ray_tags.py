"""Exact rank-one source factors for the 1×20 / 1×10 deleted B strips in F46."""
from pathlib import Path
from collections import defaultdict, Counter
from fractions import Fraction as F
from flint import fmpq_mat
from math import gcd,lcm
from random import Random
import sys,json,time
from F04_materialize_grouped_outer import from_file
p=Path(__file__).parent

def rank1(V,n):
 X=dict(V);i,v=V[0];a,b=divmod(i,n);S={j//n:t for j,t in V if j%n==b};T={j%n:t for j,t in V if j//n==a}
 if len(S)*len(T)!=len(V) or any(t*u!=v*X.get(i*n+j,0)for i,t in S.items()for j,u in T.items()):return None
 A0=[S.get(i,0)for i in range(n)];B0=[T.get(i,0)for i in range(n)];m0=gcd(*A0);m1=gcd(*B0);m0=m0 if next(x for x in A0 if x)>0 else -m0;m1=m1 if next(x for x in B0 if x)>0 else -m1
 return tuple(x//m0 for x in A0),tuple(x//m1 for x in B0)

def take(cols,cap,rng):
 S=list(cols);B=fmpq_mat(S);R0,r=B.rref();
 if r<=cap:return sorted(i for W in cols.values()for i in W),S,r
 if len(S)<=cap:return sorted(i for W in cols.values()for i in W),S,r
 # Exact small-weight omissions: a ray's multiplicity counts once for each physical product on it.
 w=[len(cols[x])for x in S];
 if r-cap<=4:
    def remove(i,rem,L):
       if rem==0:yield L;return
       for h in range(i,len(w)):
          if w[h]<=rem:yield from remove(h+1,rem-w[h],(*L,h))
    for cost in range(r-cap,5):
       for L0 in remove(0,cost,()):
          R=[v for i,v in enumerate(S)if i not in L0];b=fmpq_mat(R).rank()
          if b<=cap:return sorted(i for v in R for i in cols[v]),R,b
 best=[];winner=[];nb=0
 # Try heavy rays first, then exact rank-checked support grouping on deterministic permutations.
 for u in range(40):
    arr=sorted(S,key=lambda w:-len(cols[w]))if not u else S.copy();
    if u:rng.shuffle(arr)
    Q=[];r0=0
    for V in arr:
       if r0==cap:break
       r=fmpq_mat([*Q,V]).rank()
       if r>r0:Q.append(V);r0=r
    assert r0==cap
    H,_=fmpq_mat(Q).rref();pi=[next(j for j in range(len(S[0]))if H[i,j])for i in range(r0)];found=[]
    for X,W in cols.items():
       if all(X[j]==sum(X[k]*H[i,j]for i,k in enumerate(pi))for j in range(len(X))):found+=W
    if len(found)>len(best):best=sorted(found);winner=Q
    if len(best)==sum(map(len,cols.values())):break
 return best,winner,cap

def run():
 t0=time.time();path=p/'22x22x23_m5413_Q_odd_LITA_successive_defect_fill.txt.gz';shape=(23,22,22);K,R=from_file(path,shape);n=22;G=defaultdict(lambda:defaultdict(list));q=0
 for i,(w,V)in enumerate(R):
    P=rank1(V[1],n)
    if P:
      u,v=P;G[u][v].append(i);q+=1
 H=sorted([(sum(map(len,S.values())),fmpq_mat(list(S)).rank(),len(S),v)for v,S in G.items()],reverse=True);print('all factors',len(R),'rank-one',q,'row rays',len(G),'top',[(a,b,c)for a,b,c,d in H[:25]],flush=True)
 out={};rng=Random(4012)
 for cap in (20,10):
    old=[];obj=None
    for m,r,z,u in H:
      if m<=len(old):break
      if m-max(0,r-cap)<=len(old):continue
      keep,Q,n0=take(G[u],cap,rng)
      if len(keep)>len(old):old=keep;obj=dict(row_ray=u,column_space_basis=Q,drop_indices=keep,rank=int(n0),all_factors_on_row=m,full_column_rank=int(r));print('band',cap,'kill',len(keep),'full row',m,'full rank',r,flush=True)
    out[cap]=obj
 J=dict(source=str(path.relative_to(p.parents[2])),shape=shape,rank=5413,ratios=len(G),rankone=q,best=out,secs=time.time()-t0);(p/'F64-E35-EXPLICIT-SHORT-SQUARE-BAND-RAYS.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run()
