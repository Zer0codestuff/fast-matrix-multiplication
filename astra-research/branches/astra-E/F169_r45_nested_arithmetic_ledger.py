"""Recompile the exact rank front using nested source schemes, rather than flat leaf tapes."""
from pathlib import Path
from itertools import product, permutations, accumulate
from collections import defaultdict, Counter
from fractions import Fraction as F
import json,time
from F135_materialize_r45_fixture_leaves import stock
from F160_r45_shared_linear_counts import run as leaf_count
p=Path(__file__).parent

def direct_stage(D, Q, T0, W, sources):
 Z=tuple(list(accumulate((0,*c)))for c in W);assert tuple(map(sum,W))==D
 T=[tuple({(i,j):F(str(U[i,j]))for i,j in product(range(U.nrows()),range(U.ncols()))if U[i,j]}for U in X)for X in T0]
 out=[]
 for A in T:
   K=tuple(min(max(W[j][x]for x,y in U),max(W[j][y]for x,y in A[(j+2)%3]))for j,U in enumerate(A));M=[]
   for j,U in enumerate(A):
      k=(j+1)%3;M.append([tuple(((Z[j][x]+a)*D[k]+Z[k][y]+b,c)for (x,y),c in U.items()if a<W[j][x]and b<W[k][y])for a,b in product(range(K[j]),range(K[k]))])
   out.append((K,sources[tuple(sorted(K))],M))
 return D,out
def grouped_stage(id,sources):
 Q,T=stock(id);G=None
 for h in range(3):
   R0=Q[h:]+Q[:h];U0=[Z[h:]+Z[:h]for Z in T];L=defaultdict(list)
   for i,z in enumerate(U0):
      w=next(x for x in z[0].entries()if x);L[tuple(x/w for x in z[0].entries())].append((i,F(str(w))))
   if Counter(map(len,L.values()))=={1:3,2:24}:Q=R0;T=U0;G=L;break
 assert G is not None
 D=tuple(3*q for q in Q);out=[]
 for A,X in G.items():
   K=(3,3,3*len(X));maps=[];W=[dict()for k in range(3)]
   W[0]={divmod(i,Q[1]):F(str(v))for i,v in enumerate(A)if v}
   def phy(U,j,x,y,a=F(1)):
      k=(j+1)%3;return tuple(((3*i+x)*D[k]+3*l+y,a*v)for (i,l),v in U.items())
   maps.append([phy(W[0],0,x,y)for x,y in product(range(3),repeat=2)])
   for j in (1,2):
     k=(j+1)%3;M=[]
     for x,y in product(range(K[j]),range(K[k])):
       kk=(y//3 if j==1 else x//3);s,w=X[kk];Z=T[s][j];B={(i,l):F(str(Z[i,l]))for i,l in product(range(Z.nrows()),range(Z.ncols()))if Z[i,l]};M.append(phy(B,j,x%3,y%3,w if j==2 else F(1)))
     maps.append(M)
   out.append((K,sources[K],maps))
 return D,out

def base_cost(f,shape,raw):
 if f not in raw:raw[f]=leaf_count(f)
 O=raw[f];p0=next(q for q in permutations(range(3))if tuple(O['matrix_shape'][i]for i in q)==tuple(shape));F0=O['factor_stats'];F1=[F0[j if (j+1)%3==k else k]for j,k in zip(p0,p0[1:]+p0[:1],strict=True)];n=O['rank']
 A=F1[0]['adds']+F1[1]['adds']+n-F1[2]['unique']+F1[2]['nonzeros']-shape[0]*shape[2]
 return dict(rank=n,adds=A,scale=O['total_nonunit_scalings'])

def stage_cost(st,target,base):
 D,L=st;p0=next(q for q in permutations(range(3))if tuple(D[i]for i in q)==tuple(target));leg=tuple(j if (j+1)%3==k else k for j,k in zip(p0,p0[1:]+p0[:1],strict=True))
 counts=Counter();S=[set()for _ in range(3)];N=[0]*3
 for K,f,Map in L:
   H=tuple(K[j]for j in p0);V=base_cost(f,H,base);counts.update(V)
   for a,j in enumerate(leg):
      for W in Map[j]:
         if not W:continue
         U=tuple(sorted(W));S[a].add(U);N[a]+=1
 R=[sum(len(u)for u in V)for V in S];n=target[0]*target[2]
 assert len({i for U in S[2]for i,v in U})==n
 ex=sum(R)-sum(map(len,S))+N[2]-n;sc=sum(abs(z)!=1 for V in S for U in V for i,z in U)
 counts.update(adds=ex,scale=sc,interface_adds=ex,interface_scale=sc)
 return counts

def run():
  t=time.perf_counter();P=json.loads((p/'F135-R45-ALL-FIXTURE-LEAF-ARCHIVES.json').read_text());S={tuple(sorted(q['shape'])):q['leaf'] for q in P['leaves']};S[(2,5,8)]='2x8x5_m63_Q_F135-KauersWood63.txt.gz'
  A={};f=(3,3,6);q=(3,3,6);j='known/section6/3x3x6-r40-smirnov13-d246191.json';Q,T=stock(j);assert Q==q
  for z in (35,36,30):
    D=(6,24,z);W=((2,)*3,(8,)*3,(6,)*5+(z-30,)) if z>=35 else ((2,)*3,(8,)*3,(5,)*6)
    A[tuple(D)]=direct_stage(D,Q,T,W,S)
  Q,T=stock('derived/section6/3x6x4-r54-derived-3bb675f.json')
  # Odd permutation is applied to the source factors and shapes exactly, not to the scalar output orientation alone.
  from compose_E20_exact_rectangular import pack,permute
  from F33_p7_pencil_atlas import C
  X,V=pack(Q,[(F(1),tuple({i:F(str(w))for i,w in enumerate(M.entries())if w}for M in U))for U in T]);Q,V=permute((X,V),(0,2,1));assert Q==(3,4,6)
  T=[tuple(C([[0]*Q[(j+1)%3]for i in range(Q[j])])for j in range(3))for _ in V]
  for G,(w,U) in zip(T,V,strict=True):
   for j,L in enumerate(U):
      for i,z in L:G[j][i//G[j].ncols(),i%G[j].ncols()]=C([[z*w if j==0 else z]])[0,0]
  D=(6,24,34);A[D]=direct_stage(D,Q,T,((2,)*3,(6,)*4,(6,6,6,5,6,5)),S)
  A[(6,12,24)]=grouped_stage('known/section8/2x4x8-r51-perminov_ZT-4f864e0.json',{(3,3,6):S[(3,3,6)],(3,3,3):S[(3,3,3)]})
  A0={};child=Counter();R=[]
  from F162_r45_hierarchical_arithmetic_ledger import run as Outer
  for Tape,Archive in [('F145-12x96x82-inputs.txt','12x96x82_m44753_Q_F145-multiple-nongauge-transfers.txt.gz'),('F156-12x96x82-twolevel-inputs.txt','12x96x82_m44981_Q_F156-exact-any-two-level-no-transfer.txt.gz'),('F139-12x96x82-control-inputs.txt','12x96x82_m45069_Q_F139-exact-no-transfer.txt.gz'),('F163-12x96x82-shared-half-inputs.txt','12x96x82_m44890_Q_F163-r6-shared-half-transfer.txt.gz')]:
    M=Outer(Tape,Archive)
    V=Counter();LC=[]
    for g in M['leaves']:
       q=tuple(g['shape']);key=tuple(sorted(q))
       H=stage_cost(A[key],q,A0)if key in A else base_cost(g['leaf'],q,A0)
       assert H['rank']==g['rank'];V.update(H);LC.append(dict(leaf=g['leaf'],shape=q,**H))
    rank=V['rank'];K=dict(archive=Archive,rank=rank,signed_adds=V['adds']+M['counts']['outer_signed_adds'],nonunit_scaling=V['scale']+M['counts']['outer_nonunit_scalings'],outer_adds=M['counts']['outer_signed_adds'],outer_scaling=M['counts']['outer_nonunit_scalings'],children=LC)
    R.append(K);print({a:b if a!='children'else len(b)for a,b in K.items()},flush=True)
  O=dict(scope='Explicit nested arithmetic upper counts on exact same physical grouped recipes, using exact elementary public subleaf circuits; primitive cache at each boundary, exact transpose scatter; no CSE optimality/runtimes.',results=R,seconds=time.perf_counter()-t)
  (p/'F169-R45-NESTED-ARITHMETIC-LEDGER.json').write_text(json.dumps(O,indent=2)+chr(10))
if __name__=='__main__':run()
