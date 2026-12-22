#!/usr/bin/env python3
"""Exact replay of physically independent gauges and the small-subgraph moment mechanism."""
from collections import Counter,defaultdict,deque
from fractions import Fraction as Fr
from itertools import permutations, product, combinations
import math, json, random
from pathlib import Path
rt=Path(__file__).parent
p=(rt/'replay_dense_tile_periodic_cover.py').read_text();ns={}
exec(p[:p.index('def fixture(')],ns)
mm,sm,sc=map(ns.__getitem__,('mm','sm','sc'))
rng=random.Random(92111301);S=Counter()

def conn(B,D,H):
 V=defaultdict(list)
 for a,x,i in product(range(B),range(B),range(D)):
  u=(0,a,i);v=(1,x,H[a,x][i]);V[u].append(v);V[v].append(u)
 q=deque([(0,0,0)]);seen=set(q)
 while q:
  for v in V[q.popleft()]:
   if v not in seen:seen.add(v);q.append(v)
 return len(seen)==2*B*D

# Check exact feasibility probabilities for prescribed tagged edges in a random lift.
# Formula covers conflicts when projecting repeated local endpoints to base labels.
B,D=2,3; keys=list(product(range(B),repeat=2)); gs=list(permutations(range(D)));n0=B*D
alltiles=[dict(zip(keys,ps)) for ps in product(gs,repeat=len(keys))]
nc=sum(conn(B,D,H) for H in alltiles)
assert nc*D==len(alltiles)  # B=2 has only one fundamental cycle.
S["connected_toy_lifts"]=nc
for idx in range(300):
 E=rng.sample(list(product(range(n0),repeat=2)),1+rng.randrange(7));constraints=defaultdict(list)
 for u,v in E:
  a,i=divmod(u,D);x,j=divmod(v,D);constraints[a,x].append((i,j))
 expected=1
 for ij in constraints.values():
  if len({i for i,j in ij})!=len(ij) or len({j for i,j in ij})!=len(ij):expected=0;break
  expected*=math.factorial(D)//math.factorial(D-len(ij))
 pred=Fr(1,expected) if expected else Fr(0)
 exact=Fr(sum(all(H[u//D,v//D][u%D]==v%D for u,v in E) for H in alltiles),len(alltiles))
 assert pred==exact
 S['exact_tag_constraint_probabilities']+=1;S['constraint_conflicts']+=not expected

# Fixed connected 8-cycle tile: exact local edge-pattern probabilities under two gauges.
# Compile the local generating polynomial as a function of y=z-1 and combine four tiles.
B,D=2,2;n0=4
H={(0,0):(0,1),(0,1):(0,1),(1,0):(0,1),(1,1):(1,0)};assert conn(B,D,H)
q=((0,0),(0,1),(1,0),(1,1));boxes=list(permutations(range(n0),2));cap=Fr(3,5)
def good(u,v):return H[u//D,v//D][u%D]==v%D
loc=[0]*5
for n in range(5):
 for pat in combinations(q,n):
  c=sum(all(good(L[a],R[b]) for a,b in pat) for L,R in product(boxes,repeat=2))
  t=Fr(c,len(boxes)**2)
  assert t<=cap**n
  loc[n]+=t
  S['exact_injective_patterns']+=1
assert loc[1]==2 and loc[4]==0
fc=[Fr(1)]
for j in range(4):
 nxt=[0]*(len(fc)+len(loc)-1)
 for i,k in product(range(len(fc)),range(len(loc))):nxt[i+k]+=fc[i]*loc[k]
 fc=nxt
for k,t in enumerate(fc):
 assert t<=math.comb(16,k)*cap**k
 S['four_tile_factorial_moments']+=1
assert sum(fc[i]*3**i for i in range(len(fc))) <= (1+3*cap)**16
# False if the same local gauge is reused in all four rectangles: the same
# single candidate is simultaneously an edge in all four tiles with p=1/2.
assert Fr(1,2)>cap**4
S['reused_gauge_false_bound']+=1

# Actual fresh gauge maps on 3×3 macro grid with an ordered M2(Z/15) tape.
L,d,w,D=3,2,3,3;B=2**L;n0=B*D;M=3
elig,groups,bad,classes,in_group,routes=ns['tile_setup'](L,d,w,D)
while True:
 H={(a,x):tuple(rng.sample(range(D),D)) for a,x in product(range(B),repeat=2)}
 if conn(B,D,H):break
keys=list(product(range(M),repeat=2));gauge={key:(tuple(rng.sample(range(n0),n0)),tuple(rng.sample(range(n0),n0))) for key in keys}
assert len(set(gauge.values()))==M*M
AA={u:tuple(tuple(rng.randrange(15) for _ in range(4)) for i in range(w)) for u in range(M*n0)}
BB={u:tuple(tuple(rng.randrange(15) for _ in range(4)) for i in range(w)) for u in range(M*n0)}
E=set();mutated=set();adj=defaultdict(list)
for (I,J),(A,Bmap) in gauge.items():
 for a,b,i in product(range(B),range(B),range(D)):
  j=H[a,b][i];u=I*n0+A[a*D+i];v=J*n0+Bmap[b*D+j]
  assert (u,v) not in E;E.add((u,v));adj[0,u].append((1,v));adj[1,v].append((0,u))
  mutated.add((u,J*n0+b*D+j))
assert len(E)==M*M*B*B*D and all(len(vs)==M*B for vs in adj.values())
S['fixed_only_left_gauge_edge_disagreements']=len(E-mutated);assert E!=mutated
seen={(0,0)};todo=deque(seen)
while todo:
 for v in adj[todo.popleft()]:
  if v not in seen:seen.add(v);todo.append(v)
assert len(seen)==2*M*n0
S['connected_vertices']=len(seen)
used=set()
for (I,J),(A,Bmap) in gauge.items():
 row=lambda a,i:I*n0+A[a*D+i]
 col=lambda b,j:J*n0+Bmap[b*D+j]
 aa=lambda a,i:AA[row(a,i)]
 bb=lambda b,j:BB[col(b,j)]
 bank={(a,b,i,j,l,r):mm(aa(a,i)[l],bb(b,j)[r]) for a,b,i,j,l,r in product(range(B),range(B),range(D),range(D),range(w),range(w)) if a^b in elig}
 def use(a,b,i,y):
  j=H[a,b][i];e=row(a,i),col(b,j)
  assert e not in used and e in E;used.add(e)
  assert y==sm(mm(A,B) for A,B in zip(AA[e[0]],BB[e[1]]))
  S['owned_ordered_outputs']+=1
 for (a,b),i in product(bad,range(D)):
  use(a,b,i,sm(mm(v,w) for v,w in zip(aa(a,i),bb(b,H[a,b][i]))))
  S['bad_type_naive_outputs']+=1
 for (lr,rr),i in product(groups,range(D)):
  A0=[aa(a,i) for a in lr];js=[H[a,b][i] for a,b in zip(lr,rr)];B0=[bb(b,j) for b,j in zip(rr,js)]
  sh={}
  for l,gc in enumerate(classes):
   for pts in gc.values():sh[l,tuple(pts)]=mm(sm(A0[n][l] for n in pts),sm(B0[n][l] for n in pts))
  for q,(pa,pb,co) in enumerate(routes):
   y=[sh[l,in_group[l][q]] for l in range(w-1)]
   y.append(sc(-1,mm(sm(sc(v,A0[a][l]) for a,l,v in pa),sm(sc(v,B0[b][r]) for b,r,v in pb))))
   bad_y=y.copy()
   for (a,b,l,r),z in co.items():
    y.append(sc(z,bank[lr[a],rr[b],i,js[b],l,r]));bad_y.append(sc(z,mm(B0[b][r],A0[a][l])))
    S['literal_bank_reads']+=1
   val=sm(y);use(lr[q],rr[q],i,val)
   S['signed_outputs']+=1;S['wrong_order_mutants']+=val!=sm(bad_y)
assert used==E and S['wrong_order_mutants']
# Numeric proof controls are rational and check maxima over s/m<=1/120.
c0=Fr(83,200);rho=Fr(1,10);sig=Fr(1,120);b=Fr(3,10);dr=Fr(14,2500)
GB=c0*rho-dr-2*b*sig-sig-(2*rho+sig)**2/2
GS=dr/2-b*sig-dr**2/2
assert 4**200>3**200*2**83 and GB>0 and GS>0 and dr/2-b*sig>Fr(1,4000)
result={**S,'strict_bank_margin_lower_per_m':str(GB),'strict_shared_margin_lower_per_m':str(GS)}
(rt/'DENSE-TILE-INDEPENDENT-RELABELINGS-NO-SHEETS-REPLAY.json').write_text(json.dumps(result,indent=2)+'\n');print(result)
