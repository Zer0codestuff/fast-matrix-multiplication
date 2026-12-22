#!/usr/bin/env python3
"""Finite NG(4,3) (characteristic 2) and exact ordered signed-tape routing."""
from collections import Counter,defaultdict,deque
from itertools import product,combinations
from pathlib import Path
import random,json
R=random.Random(10777302);S=Counter();rt=Path(__file__).parent
p=(rt/'replay_dense_tile_periodic_cover.py').read_text();ns={}
exec(p[:p.index('def fixture(')],ns)
mm,sm,sc=map(ns.__getitem__,('mm','sm','sc'))
def fmul(a,b):
 c=0
 while b:
  if b&1:c^=a
  b>>=1;a<<=1
  if a&16:a^=19
 return c
def powr(a,e):
 t=1
 while e:
  if e&1:t=fmul(a,t)
  e>>=1;a=fmul(a,a)
 return t
B=16;tags=tuple(a for a in range(1,B) if powr(a,4)==a);D=len(tags);n=B*D
assert D==3 and {0,*tags}=={powr(a,5) for a in range(B)}
H={};actual=set();nbs=[0]*n
for a,x in product(range(B),repeat=2):
 if a==x:H[a,x]=tuple(range(D));continue
 tagrow=[]
 for i,u in enumerate(tags):
  vals=[j for j,v in enumerate(tags) if fmul(u,v)==powr(a^x,5)]
  assert len(vals)==1;j=vals[0];tagrow.append(j)
  actual.add((a*D+i,x*D+j));nbs[a*D+i]|=1<<(x*D+j)
 H[a,x]=tuple(tagrow)
 assert len(set(tagrow))==D
assert len(actual)==B*(B-1)*D
for a,b in combinations(range(n),2):
 if a//D!=b//D:assert nbs[a]&nbs[b];S['Mobius_common_neighbors']+=1
for a,b,c in combinations(range(n),3):
 assert (nbs[a]&nbs[b]&nbs[c]).bit_count()<=2;S['tested_K33_side_triples']+=1
L,d,w=4,2,3
eligible,groups,bad,classes,in_group,routes=ns['tile_setup'](L,d,w,D)
assert all((a,a) in bad for a in range(B))
G={(0,0),(0,1),(1,0),(1,1)}
E=set();done=set();gxs={}
for I,J in G:
 C1=R.sample(range(n),n);C2=R.sample(range(n),n);gxs[I,J]=(C1,C2)
 for a,b in actual:E.add((C1[a]+I*n,C2[b]+J*n))
assert len(E)==len(G)*len(actual)
left=defaultdict(set);right=defaultdict(set)
for i,j in E:left[i].add(j);right[j].add(i)
seen={(0,0)};todo=deque(seen)
while todo:
 s,i=todo.popleft()
 for j in (left if s==0 else right)[i]:
  v=(1-s,j)
  if v not in seen:seen.add(v);todo.append(v)
assert len(seen)==4*n and all(len(q)==2*(B-1) for q in list(left.values())+list(right.values()))
S['whole_graph_connected_vertices']=len(seen)
mat=lambda:tuple(R.randrange(15) for _ in range(4))
A={u:tuple(mat() for _ in range(w)) for u in range(2*n)}
Bdata={u:tuple(mat() for _ in range(w)) for u in range(2*n)}
for I,J in sorted(G):
 C1,C2=gxs[I,J]
 pa=lambda a,i:C1[a*D+i]+I*n
 pb=lambda b,j:C2[b*D+j]+J*n
 aa=lambda a,i:A[pa(a,i)]
 bb=lambda b,j:Bdata[pb(b,j)]
 bank={(a,b,i,j,l,r):mm(aa(a,i)[l],bb(b,j)[r]) for a,b,i,j,l,r in product(range(B),range(B),range(D),range(D),range(w),range(w)) if a^b in eligible}
 def out(a,b,i,y):
  assert a!=b
  j=H[a,b][i];e=pa(a,i),pb(b,j)
  assert e in E and e not in done;done.add(e)
  assert y==sm(mm(u,v) for u,v in zip(A[e[0]],Bdata[e[1]]))
 for (a,b),i in product(bad,range(D)):
  if a==b:S['skipped_artificial_diagonal_outputs']+=1;continue
  out(a,b,i,sm(mm(u,v) for u,v in zip(aa(a,i),bb(b,H[a,b][i]))))
  S['classical_kept_bad_type_outputs']+=1
 for (L0,R0),tag in product(groups,range(D)):
  A0=[aa(a,tag) for a in L0];js=[H[a,b][tag] for a,b in zip(L0,R0)];B0=[bb(b,j) for b,j in zip(R0,js)]
  sh={}
  for l,gc in enumerate(classes):
   for pts in gc.values():sh[l,tuple(pts)]=mm(sm(A0[n][l] for n in pts),sm(B0[n][l] for n in pts))
  for i,(pa0,pb0,co) in enumerate(routes):
   y=[sh[l,in_group[l][i]] for l in range(w-1)]
   y.append(sc(-1,mm(sm(sc(v,A0[a][l]) for a,l,v in pa0),sm(sc(v,B0[b][r]) for b,r,v in pb0))))
   ybad=y.copy()
   for (a,b,l,r),z in co.items():
    p,q=L0[a],R0[b]
    y.append(sc(z,bank[p,q,tag,js[b],l,r]))
    ybad.append(sc(z,mm(B0[b][r],A0[a][l])))
    S['literal_bank_reads']+=1
    S['bank_reads_on_deleted_base_diagonal']+=p==q
   val=sm(y);out(L0[i],R0[i],tag,val)
   S['signed_kept_outputs']+=1;S['wrong_order_mutants']+=val!=sm(ybad)
assert done==E and S['bank_reads_on_deleted_base_diagonal'] and S['wrong_order_mutants']
S['qualified_edge_outputs']=len(done)
(rt/'DENSE-TILE-PROJECTIVE-NORM-DETERMINISTIC-REPLAY.json').write_text(json.dumps(S,indent=2)+'\n');print(S)
