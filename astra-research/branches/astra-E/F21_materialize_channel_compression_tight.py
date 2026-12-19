"""Full exact channel-compressed witness with independently replayable simple fallback leaves."""
from pathlib import Path
from fractions import Fraction as F
from collections import defaultdict
from itertools import product,permutations,accumulate
from time import perf_counter
from math import gcd,lcm
import json
from E48_outer_flag_gauges import read as outer_read
from five_cut_transport import ROOT
from F04_materialize_grouped_outer import from_file,put
from compose_E20_exact_rectangular import pack,kron,naive
p=Path(__file__).parent
def run():
  tm=perf_counter();D=(32,48,58);J=json.load(open(p/'F03-OUTER-COMMON-GROUPING-cap64-mode1.json'))['sources']
  S=json.load(open(p/'F14-TWO-SIDED-COMPRESSED-STACKED-TAILS-cap64.json'))['all']
  Z=next(u for u in S if tuple(u['target'])==D);W=J[Z['object']['outer_id']];Q=tuple(W['shape'])
  cert=json.load(open(p/'F15-CHANNEL-FACTORIZATION-32x48x58.json'))
  compressed={tuple(U['group']):{z['r']:z for z in U['compressed_tail_certificates']}for U in cert['record']}
  db=json.load(open(ROOT/'.local/ref/renew/solven.json'))['schemes']
  R=next(q for q in db if q.get('file')==W['file'])
  def data(q,R):
      return [tuple([(u//q[(j+1)%3],u%q[(j+1)%3],F(str(v)))for u,v in enumerate(list(V))if v]for j,V in enumerate(U))
              for U in outer_read(q,R)]
  def check(q,T):
      V=defaultdict(F)
      for X in T:
         for ((i,j,a),(s,k,b),(t,u,c))in product(*X):V[i,j,s,k,t,u]+=a*b*c
      return {k:v for k,v in V.items()if v}=={(i,j,j,k,k,i):1 for i,j,k in product(*map(range,q))}
  T=data(Q,R);assert check(Q,T)
  P=[[(D[j]//Q[j])+int(u<D[j]%Q[j])for u in range(Q[j])]for j in range(3)]
  O=[list(accumulate((0,*A)))for A in P]
  E=[tuple(min(max(P[j][u]for u,v,s in X[j]),max(P[j][v]for u,v,s in X[(j+2)%3]))for j in range(3))for X in T]
  @__import__('functools').lru_cache(None)
  def base(q,r):
      for W in db:
          if sorted(q)!=sorted(W.get('format',[]))or W.get('rank')!=r or not W.get('multiplications')or not set(W.get('fields',[]))&{'Q','Z','ZT'}or W.get('commutative')or W.get('border'):continue
          T=data(q,W)
          if check(q,T):
              h,a=pack(q,[(F(1),tuple({u*q[(k+1)%3]+v:w for u,v,w in V}for k,V in enumerate(X)))for X in T])
              return (h,a),W['file']
      assert False,(q,r)
  def append(A,B):
      a,X=A;b,Y=B
      assert a[:2]==b[:2];n=(a[0],a[1],a[2]+b[2]);Z=[]
      for skip,q,W in ((0,a,X),(a[2],b,Y)):
          for w,(U,V,C)in W:
             Z.append((w,(U,tuple(((i//q[2])*n[2]+i%q[2]+skip,z)for i,z in V),tuple((i+skip*n[0],z)for i,z in C))))
      return n,Z
  def official(sub):
      f=ROOT/'.local/ref/FastMatrixMultiplication/schemes'/sub;A=json.load(open(f));n=tuple(A['n'])
      T=pack(n,[(F(1),tuple({i:F(str(a))for i,a in enumerate(U)if a}for U in W))for W in zip(A['u'],A['v'],A['w'],strict=True)])
      assert len(T[1])==A['m']
      return T,f.name
  cache={}
  def getleaf(K):
      K=tuple(K)
      if K in cache:return cache[K]
      q=tuple(sorted(K));R0=None
      if q==(16,16,16):
          R0=p/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz';h,V=from_file(R0,K);prov=[R0.name]
      elif q==(16,16,17):
          R0=p/'16x16x17_m2385_Q_odd_LITA_successive_defect_fill.txt.gz';h,V=from_file(R0,K);prov=[R0.name]
      elif q==(16,16,18):
          R0=p/'16x16x16_m2228_Q_even_F07S-inner-LITA.txt.gz'
          B,g=official('known/avivorly/2x16x16_m366_Q.json')
          from compose_E20_exact_rectangular import permute
          h,V=append(from_file(R0,(16,16,16)),permute(B,(1,2,0)));assert h==q
          prov=[R0.name,'direct append',g]
      elif q==(8,16,16):
          (h,V),f=official('results/Q/8x16x16_m1230_Q.json');prov=[f]
      elif q==(9,16,16):
          (h,V),f=official('results/ZT/9x16x16_m1380_ZT.json');prov=[f]
      else:raise ValueError((q,K))
      if h!=K:
          from compose_E20_exact_rectangular import permute
          h,V=permute((h,V),next(u for u in permutations(range(3))if tuple(h[i]for i in u)==K))
      assert h==K
      cache[K]=(V,prov)
      if R0 is None or 'append' in str(prov):
          f=p/('x'.join(map(str,K))+f'_m{len(V)}_Q_F21-inner.txt.gz');put(f,K,len(V),iter(V))
      return cache[K]
  G0=[(a,list(B))for a,B,V,r in Z['object']['groups']]
  seen={u for a,B in G0 for u in B};G0 += [(0,[t])for t in range(len(T))if t not in seen]
  assert sorted(t for a,B in G0 for t in B)==list(range(len(T)))
  def ordinary(A,t,k,r,scalar=F(1)):
      b=(A+1)%3;return [((O[A][i]+k)*D[b]+O[b][j]+r,w*scalar)for i,j,w in T[t][A]if k<P[A][i] and r<P[b][j]]
  def group(a,G):
      b,c=(a+1)%3,(a+2)%3;A=max(E[t][a]for t in G);B=max(E[t][b]for t in G)
      mid=compressed.get(tuple(G),{});scales=[]
      for t in G:
          v=T[t][a][0][2];scales.append(v)
          assert [(i,j,w/v)for i,j,w in T[t][a]]==[(i,j,w/T[G[0]][a][0][2])for i,j,w in T[G[0]][a]]
      width=sum(E[t][c]for t in G)-sum(len(x['terms'])-x['rank']for x in mid.values())
      AM=[[ (u,v/scales[0])for u,v in ordinary(a,G[0],i,j)]for i,j in product(range(A),range(B))]
      R=[];S=[]
      for r in range(max(E[t][c]for t in G)):
         if r in mid:
            F0=mid[r]
            for U,V in zip(F0['B'],F0['C'],strict=True):
                x=[[] for _ in range(B)];y=[[] for _ in range(A)]
                for (j,u),w in U:x[j].append((u,F(w)))
                for (j,u),w in V:y[j].append((u,F(w)))
                R.append(x);S.append(y)
         else:
            for t,w in zip(G,scales,strict=True):
               if r>=E[t][c]:continue
               R.append([ordinary(b,t,j,r)if j<E[t][b]else [] for j in range(B)])
               S.append([ordinary(c,t,r,j,w)if j<E[t][a]else [] for j in range(A)])
      assert len(R)==len(S)==width
      BM=[R[h][j]for j,h in product(range(B),range(width))]
      CM=[S[h][j]for h,j in product(range(width),range(A))]
      O0=[AM,BM,CM];Z=[];D0=[]
      for P0 in O0:
         den=lcm(*(x.denominator for T0 in P0 for i,x in T0))
         D0.append(den);Z.append([[(i,int(x*den))for i,x in T0]for T0 in P0])
      return (A,B,width),(Z,D0),(a,b,c)
  groups=[]
  for a,G in G0:
      K,M,rot=group(a,G);V,prov=getleaf(K);groups.append((G,K,M,rot,V,prov))
  N=sum(len(V)for _,__,___,____,V,_____ in groups);assert N==41260,N
  out0=[]
  def dump():
      for G,K,(M,den),rot,V,prov in groups:
         active=0
         z=lcm(*den)
         for w,F0 in V:
            W0=[None]*3
            for ax,H in enumerate(F0):
               S=defaultdict(int);P0=M[ax]
               for u,x in H:
                   for i,y in P0[u]:S[i]+=x*y
               R0=sorted((u,x)for u,x in S.items()if x)
               if not R0:break
               g=gcd(*(x for u,x in R0));w*=F(g,den[ax]);W0[rot[ax]]=[(u,x//g)for u,x in R0]if g!=1 else R0
            if all(W0):active+=1;yield w,W0
         out0.append(dict(group=G,shape=K,count=len(V),active=active,source=prov))
  path=p/f'32x48x58_m{N}_Q_F21-compressed-channels.txt.gz';sha=put(path,D,N,dump())
  assert sum(q['active']for q in out0)==N
  X=dict(shape=D,source=W['file'],rank=N,artifact=path.name,groups=out0,sha256=sha,seconds=perf_counter()-tm)
  (p/(path.name.removesuffix('.txt.gz')+'-certificate.json')).write_text(json.dumps(X,indent=2)+'\n');print({k:v for k,v in X.items()if k!='groups'},flush=True)
if __name__=='__main__':run()
