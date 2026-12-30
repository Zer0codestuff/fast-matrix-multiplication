#!/usr/bin/env python3
from itertools import combinations,product,permutations
from fractions import Fraction
from collections import Counter,deque
from math import comb
import random,json
C=Counter()
def ck(v,key):
 assert v,key
 C[key]+=1

# Small exact random-partition spaces and cardinality profiles.
def parts(xs,c):
 if not xs:yield ();return
 a=xs[0]
 for tail in combinations(xs[1:],c-1):
  b=(a,)+tail
  rem=tuple(x for x in xs if x not in b)
  for t in parts(rem,c):yield (b,)+t

for n,c in [(4,2),(6,2),(8,2),(8,4),(9,3),(12,4)]:
 ps=list(parts(tuple(range(n)),c))
 for s in range(1,n+1):
  S=set(range(s));j=s//2
  count=sum(all(len(S&set(b))!=1 for b in p) for p in ps)
  if s==1:ck(count==0,'singleton_partition_zero');continue
  if j<=n//c:
   bound=Fraction(comb(n//c,j))*Fraction(comb(c*j,s) if c*j>=s else 0,comb(n,s))
   ck(Fraction(count,len(ps))<=bound,'exact_partition_union_bound')
# Exact constant guards, exp <3 used in proof.
c=16
ck(17**3<2**13,'pigeonhole_constant')
ck(Fraction(243,8000)<Fraction(1,16),'expansion_constant')
ck(Fraction(1,4)**2/(1-Fraction(1,4))<1,'expansion_union_sum')
rng=random.Random(301511)
for n in (6,8,10,12):
 for _ in range(14):
  pp=[]
  for j in range(3):
   a=list(range(n));rng.shuffle(a);pp.extend(tuple(a[i:i+2]) for i in range(0,n,2))
  families={}
  for x in product((0,1),repeat=n):
   prof=tuple(sum(x[i] for i in b) for b in pp)
   families.setdefault(prof,[]).append(x)
  for fam in families.values():
   for a,b in combinations(fam,2):
    S={i for i in range(n) if a[i]!=b[i]}
    ck(S and all(len(S&set(bl))!=1 for bl in pp),'literal_profile_difference')
  ck(sum(map(len,families.values()))==2**n,'literal_profile_partition')

# NAE truth and chaining.
def nae(xs):return len(set(xs))>1
for d in range(3,10):
 for xs in product((0,1),repeat=d):
  if d>=4:
   ck(nae(xs)==any(nae((xs[0],xs[1],u)) and nae((1-u,)+xs[2:]) for u in (0,1)),'literal_nae_decomposition')
  if d==3:
   feasible=any(all(a!=b for a,b in zip(xs,col)) for col in permutations(range(3)))
   ck(feasible==nae(xs),'literal_nae_triangle_truth')
# General count clauses all small arities.
def count_clauses(ids,v):
 return [tuple((i,False) for i in z) for z in combinations(ids,v+1)]+[tuple((i,True) for i in z) for z in combinations(ids,len(ids)-v+1)]
for n in range(1,11):
 for v in range(n+1):
  clauses=count_clauses(tuple(range(n)),v)
  for bits in product((0,1),repeat=n):
   ck(all(any(bits[i]==pos for i,pos in cl) for cl in clauses)==(sum(bits)==v),'literal_count_clause_truth')

class G:
 def __init__(self):self.e=set();self.ne=[];self.kind=[]
 def v(self,kind):i=len(self.ne);self.ne.append(set());self.kind.append(kind);return i
 def edge(self,a,b):
  assert a!=b and b not in self.ne[a]
  self.ne[a].add(b);self.ne[b].add(a);self.e.add(tuple(sorted((a,b))))
 def clique(self,l):
  for a,b in combinations(l,2):self.edge(a,b)
 def colors(self,co,p,key):
  ck(len(co)==len(self.ne) and all(0<=z<p for z in co),key+'_size')
  for a,b in self.e:ck(co[a]!=co[b],key+'_edge')

# Build a full actual graph from count clauses, with copies and reveal
# coordinates, for small inputs. K-color lift of H uses distinct extra
# anchor leaves. Each gadget is represented by literal vertices/edges.
class Build:
 def __init__(self,n,blocks,counts,k,vertex_mode):
  self.g=G();self.k=k;self.n=n;self.vertex_mode=vertex_mode
  self.anchor=[self.g.v(('anchor',j)) for j in range(3)]
  self.g.clique(self.anchor)
  self.uses={a:[] for a in self.anchor}
  self.eq=[];self.tris=[];self.steps=[];self.vars=[]
  for i in range(n):self.newvar()
  for ids,v in zip(blocks,counts):
   for cl in count_clauses(ids,v):
    self.clause(list(cl)+[(-1,False)])
  self.reveal=[self.occ(self.vars[i][0]) for i in range(n)]
  # reserve distinct base anchor leaves for each possible reveal.
  self.future=[[self.occ(a) for a in self.anchor] for _ in range(n)]
  self.reserve=[[self.occ(a) for _ in range(n)] for a in self.anchor]
  self.finish_trees(3)
  H=len(self.g.ne)
  extras=[]
  for j in range(3,k):
   a=self.g.v(('anchor',j));extras.append(a);self.uses[a]=[]
   for b in self.anchor+extras[:-1]:self.g.edge(a,b)
  for a in extras:
   for v in range(H):
    if v in self.anchor:continue
    self.g.edge(v,self.occ(a))
   for i in range(n):self.future[i].append(self.occ(a))
   self.reserve.append([self.occ(a) for _ in range(n)])
  self.anchor+=extras
  if extras:self.finish_trees(k)
  ck(max(map(len,self.g.ne))<=2*k-2,'literal_initial_degree')
  # all initial roots for complements have an explicit pair and B use.
 def newvar(self):
  i=len(self.vars);a=self.g.v(('var',i,True));b=self.g.v(('var',i,False));self.vars.append((a,b))
  self.uses[a]=[];self.uses[b]=[]
  self.g.edge(a,b);self.g.edge(a,self.occ(self.anchor[2]));self.g.edge(b,self.occ(self.anchor[2]))
  return i
 def occ(self,a):
  v=self.g.v(('copy',a));self.uses[a].append(v);return v
 def node(self,lit):
  i,pos=lit
  return self.anchor[0 if pos else 1] if i<0 else self.vars[i][0 if pos else 1]
 def clause(self,L):
  # OR appended false, possibly 2 entries: duplicate false to make NAE3.
  if len(L)==2:L=L+[( -1,False)]
  if len(L)==3:
   tri=[self.g.v(('tri',len(self.tris))) for _ in range(3)]
   self.g.clique(tri);occ=[self.occ(self.node(l)) for l in L]
   for a,b in zip(tri,occ):self.g.edge(a,b)
   self.tris.append((L,tri));return
  u=self.newvar();self.steps.append((u,tuple(L)))
  self.clause(L[:2]+[(u,True)])
  self.clause([(u,False)]+L[2:])
 def equal_group(self,a,b,c,p):
  clique=[self.g.v(('eq',len(self.eq))) for _ in range(p-1)]
  self.g.clique(clique)
  for v in (a,b,c):
   for u in clique:self.g.edge(v,u)
  self.eq.append((a,b,c,clique,p))
 def tree(self,root,ls,p):
  # Ensure at least two leaves; unused leaf private. Each internal
  # terminal degree <=2(p-1), every listed leaf receives just one use.
  if len(ls)==0:return
  if len(ls)==1:ls=ls+[self.g.v(('copy',root))]
  def go(a,L):
   assert len(L)>=2
   mid=len(L)//2;children=[]
   for sub in (L[:mid],L[mid:]):
    if len(sub)==1:b=sub[0]
    else:b=self.g.v(('copy',root))
    children.append((b,sub))
   self.equal_group(a,children[0][0],children[1][0],p)
   for b,sub in children:
    if len(sub)>1:go(b,sub)
  go(root,ls)
 def finish_trees(self,p):
  old=self.uses;self.uses={}
  for a,ls in old.items():self.tree(a,ls,p)
  # retain base keys as empty only if needed (no more base uses).
 def extend(self,bit,perm):
  vals=list(bit)+[None]*(len(self.vars)-len(bit))
  def lv(l):
   j,pos=l
   return int(pos) if j<0 else int(vals[j]==pos)
  # new variable auxiliary choices computed in creation order.
  for u,L in self.steps:
   a,b=lv(L[0]),lv(L[1])
   tail=[lv(x) for x in L[2:]]
   avail=[z for z in (0,1) if nae((a,b,z)) and nae(tuple([1-z]+tail))]
   if not avail:return None
   vals[u]=avail[0]
  if any(not nae(tuple(lv(x) for x in L)) for L,tri in self.tris):return None
  co=[None]*len(self.g.ne)
  for i,(tag,*v) in enumerate(self.g.kind):
   if tag=='anchor':co[i]=perm[v[0]]
   elif tag=='var':co[i]=perm[0 if vals[v[0]]==v[1] else 1]
   elif tag=='copy':co[i]=co[v[0]]
  # Equality clique values determined by terminal and palette size.
  for a,b,c,z,p in self.eq:
   ck(co[a]==co[b]==co[c],'literal_equal_terminals')
   allowed=[x for x in perm[:p] if x!=co[a]]
   for x,y in zip(z,allowed):co[x]=y
  for L,tri in self.tris:
   want=[perm[0 if lv(a) else 1] for a in L]
   z=next(per for per in permutations(perm[:3]) if all(x!=y for x,y in zip(per,want)))
   for a,b in zip(tri,z):co[a]=b
  assert all(x is not None for x in co)
  self.g.colors(co,self.k,'literal_graph')
  return co
 def reveal_test(self,bit,perm,co):
  # physically insert each candidate edge or vertex for one hidden
  # assignment; the extension assignment of original vertices is fixed.
  cc=co[:]
  for i,val in enumerate(bit):
   opp=1 if val else 0
   if self.vertex_mode:
    v=self.g.v(('reveal',i));cc.append(perm[opp])
    for j,w in enumerate(self.future[i]):
     if j!=opp:self.g.edge(v,w)
    self.g.edge(v,self.reveal[i])
   else:self.g.edge(self.reveal[i],self.future[i][opp])
   ck(max(map(len,self.g.ne))<=2*self.k-2,'literal_revealed_degree')
   self.g.colors(cc,self.k,'literal_revealed_graph')
  return cc
# Test every small count profile assignment, actual graphs and distinct
# global names. Keep physical reveal tests on independent graphs.
for k in (3,4,5):
 for n,blocks in [(3,[(0,1,2)]),(4,[(0,1,2),(1,2,3)])]:
  profiles=list(product(*[range(len(b)+1) for b in blocks]))
  for counts in profiles:
   B=Build(n,blocks,counts,k,False)
   distinct=[]
   for bit in product((0,1),repeat=n):
    ok=all(sum(bit[i] for i in b)==v for b,v in zip(blocks,counts))
    for perm in (tuple(range(k)),tuple(reversed(range(k)))):
     co=B.extend(bit,perm)
     ck((co is not None)==ok,'literal_count_graph_projection')
     if co is not None and perm==tuple(range(k)):distinct.append((bit,co))
   for (a,co),(b,cc) in combinations(distinct,2):
    ck(sum(co[B.vars[i][0]]!=cc[B.vars[i][0]] for i in range(n))==sum(x!=y for x,y in zip(a,b)),'literal_original_root_distance')
   if distinct:
    bit,co=distinct[0]
    cc=B.extend(bit,tuple(reversed(range(k))))
    for j,a in enumerate(B.anchor):
     if co[a]!=cc[a]:
      ck(all(co[z]!=cc[z] for z in B.reserve[j]),'literal_anchor_copy_cost')
    for mode in (False,True):
     D=Build(n,blocks,counts,k,mode);co=D.extend(bit,tuple(range(k)));D.reveal_test(bit,tuple(range(k)),co)

# Mistake vector injection, with arbitrary deterministic contextual guesses.
for n in range(1,12):
 for rep in range(6):
  seen=set()
  for bits in product((0,1),repeat=n):
   prefix=();mist=[]
   for i,b in enumerate(bits):
    pred=(sum(prefix)+rep+i+sum(j*z for j,z in enumerate(prefix)))%2
    mist.append(pred!=b);prefix+=b,
   key=tuple(mist)
   ck(key not in seen,'mistake_vector_injective')
   seen.add(key)
  ck(len(seen)==2**n,'mistake_vector_complete')
for n in (64,128,256,512,1024,2048):
 ck(sum(comb(n,j) for j in range(n//64+1))<=(n+1)*2**(n//8),'mistake_ball_integer_guard')

# Actual binary path merge old/new orientation and leaf sides, both
# a direct edge and a connecting path of length 3.
for m in range(2,34,2):
 for a,b in product((0,1),repeat=2):
  old=[a^(i%2) for i in range(m)]+[b^(i%2) for i in range(m)]
  for i,j in product((0,m-1),repeat=2):
   same=old[i]==old[m+j]
   for u,v in product((0,1),repeat=2):
    now=[u^(i%2) for i in range(m)]+[v^(i%2) for i in range(m)]
    if now[i]!=now[m+j]:
     ck(not same or sum(x!=y for x,y in zip(old,now))>=m,'binary_merge_full_path_flip')
     mid1=1-now[i];mid2=now[i]
     ck(now[i]!=mid1 and mid1!=mid2 and mid2!=now[m+j],'binary_vertex_merge_literal_path')

# Elementary finite induced graph checks (not asymptotic graph solver):
# connectedness, blocks, GDP deficit, and small non-GDP witnesses.
def connected(S,ne):
 if not S:return False
 r={next(iter(S))};q=list(r)
 for u in q:
  for v in ne[u]&S-r:r.add(v);q.append(v)
 return r==S
def isblock(S,ne):
 return len(S)>=2 and connected(S,ne) and all(connected(S-{a},ne) for a in S)
def blocks(S,ne):
 allb=[]
 for l in range(2,len(S)+1):
  for tup in combinations(sorted(S),l):
   a=frozenset(tup)
   if isblock(a,ne):allb.append(a)
 return [a for a in allb if not any(a<b for b in allb)]
def clique(S,ne):return all(S-{x}<=ne[x] for x in S)
def cycle(S,ne):return len(S)>=3 and all(len(ne[x]&S)==2 for x in S)
def gdp(S,ne):
 return connected(S,ne) and all(clique(a,ne) or cycle(a,ne) for a in blocks(S,ne))
def bfs(root,S,ne):
 d={root:0};parent={root:None};Q=[root]
 for u in Q:
  for v in sorted(ne[u]&S):
   if v not in d:d[v]=d[u]+1;parent[v]=u;Q.append(v)
 return d,parent
def path(u,v,p):
 a=[];b=[];x=u;y=v
 while x is not None:a.append(x);x=p[x]
 while y is not None:b.append(y);y=p[y]
 c=next(x for x in a if x in b)
 return a[:a.index(c)+1]+list(reversed(b[:b.index(c)]))
def smallS(root,ne,k):
 allv=set(range(len(ne)));dd,par=bfs(root,allv,ne);comp=set(dd)
 if len(comp)==k+1 and clique(comp,ne):return comp
 for R in range(max(dd.values())+1):
  ball={u for u in comp if dd[u]<=R}
  slack=[x for x in ball if len(ne[x])<k]
  if slack:return set(path(root,slack[0],par))
  if gdp(ball,ne):continue
  bb=next(a for a in blocks(ball,ne) if not clique(a,ne) and not cycle(a,ne))
  _,P=bfs(root,ball,ne);cs=[]
  for u in sorted(bb):
   for v in sorted(ne[u]&bb):
    if u<v and P[u]!=v and P[v]!=u:
     z=path(u,v,P);E={tuple(sorted((a,b))) for a,b in zip(z,z[1:]+z[:1])}
     ck(set(z)<=bb,'fundamental_cycle_inside_block')
     cs.append((set(z),E))
  pair=next((x,y) for x,y in combinations(cs,2) if x[1]&y[1])
  A=set(pair[0][0]|pair[1][0])
  while clique(A,ne):
   eA={tuple(sorted((u,v))) for u in A for v in ne[u]&A if u<v}
   add=next(z for z,E in cs if z-A and E&eA)
   A|=add
  ck(not gdp(A,ne),'literal_non_gdp_cycle_union')
  S=A|set(path(root,next(iter(A)),P))
  ck(not gdp(S,ne) and root in S,'literal_connected_witness')
  return S
 raise AssertionError('no repair witness')

def graph(n,edges):
 ne=[set() for _ in range(n)]
 for a,b in edges:ne[a].add(b);ne[b].add(a)
 return ne
for n in range(2,6):
 E=list(combinations(range(n),2))
 for m in range(1<<len(E)):
  e=[a for i,a in enumerate(E) if m>>i&1];ne=graph(n,e);V=set(range(n))
  if not connected(V,ne):continue
  for k in (3,4):
   if max(map(len,ne))>k or clique(V,ne) and n==k+1:continue
   if gdp(V,ne):
    ck(3*k*(k*n-2*len(e))>=n,'gdp_degree_deficit')
   for root in V:
    S=smallS(root,ne,k)
    ck(root in S and connected(S,ne),'repair_connected_subset')
    ck(any(len(ne[v])<k for v in S) or not gdp(S,ne),'repair_structural_certificate')
# Non-GDP radius witnesses on cubic graphs and larger GDP block examples.
for n in (6,8,10):
 for attempt in range(40):
  # random finite graph fixture only, max degree <=3
  E=list(combinations(range(n),2));rng.shuffle(E);ne=[set() for _ in range(n)]
  for a,b in E:
   if len(ne[a])<3 and len(ne[b])<3 and rng.randrange(3)!=0:ne[a].add(b);ne[b].add(a)
  for r in range(n):
   S=smallS(r,ne,3)
   ck(r in S and connected(S,ne),'deeper_repair_subset')
# Exact arbitrary partial matching recolor tests with frozen outside.
for ne in [graph(5,[(0,1),(1,2),(2,3),(3,0),(0,4),(2,4)]),graph(4,[(0,1),(1,2),(2,3),(3,0),(0,2)])]:
 n=len(ne);E=[(u,v) for u in range(n) for v in ne[u] if u<v]
 for attempt in range(36):
  p={e:rng.choice(list(permutations(range(3)))) for e in E}
  for root in range(n):
   S=smallS(root,ne,3);outside=set(range(n))-S
   for old0 in product(range(3),repeat=n-1):
    old0=list(old0);old0.insert(root,None)
    if any(u!=root and v!=root and p[u,v][old0[u]]==old0[v] for u,v in E):continue
    valid=False
    for new in product(range(3),repeat=len(S)):
     co=old0[:]
     for u,x in zip(sorted(S),new):co[u]=x
     if all(p[u,v][co[u]]!=co[v] for u,v in E):valid=True;break
    ck(valid,'literal_dp_frozen_outside_repair')
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
