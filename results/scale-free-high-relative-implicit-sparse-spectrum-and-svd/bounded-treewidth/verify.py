#!/usr/bin/env python3
"""Exact rational bounded-port and energy-lift controls; no production FMM."""
from fractions import Fraction as F
from collections import defaultdict, Counter
from itertools import combinations
import random,json
cnt=Counter()
def p2(e): return F(2**e) if e>=0 else F(1,2**(-e))
def zeros(m,n):return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)]for i in range(n)]
def diag(d):return [[v if i==j else F(0)for j in range(len(d))]for i,v in enumerate(d)]
def tr(A):return [list(x)for x in zip(*A)]
def mm(A,B):return [[sum((p*q for p,q in zip(a,b)),F(0)) for b in zip(*B)]for a in A]
def mv(A,x):return [sum((p*q for p,q in zip(a,x)),F(0))for a in A]
def add(A,B,s=1):return [[a+s*b for a,b in zip(u,v)]for u,v in zip(A,B)]
def sc(A,s):return [[s*x for x in a]for a in A]
def sub(A,I,J):return [[A[i][j]for j in J]for i in I]
def dot(x,y):return sum((a*b for a,b in zip(x,y)),F(0))
def qf(A,x):return dot(x,mv(A,x))
def vf(x,y,s=1):return [a+s*b for a,b in zip(x,y)]
def inv(A):
 n=len(A);B=[list(a)+b for a,b in zip(A,eye(n))]
 for k in range(n):
  p=next(i for i in range(k,n)if B[i][k]);B[k],B[p]=B[p],B[k];z=B[k][k];B[k]=[x/z for x in B[k]]
  for i in range(n):
   if i!=k and B[i][k]:B[i]=vf(B[i],B[k],-B[i][k])
 return [x[n:]for x in B]
def inertia(A):
 B=[r[:]for r in A];p=m=z=0
 while B:
  n=len(B);k=next((i for i in range(n)if B[i][i]),None)
  if k is None:
   ij=next(((i,j)for i in range(n)for j in range(i+1,n)if B[i][j]),None)
   if ij is None:z+=n;break
   I=list(ij);p+=1;m+=1
  else:
   I=[k];p+=B[k][k]>0;m+=B[k][k]<0
  J=[i for i in range(n)if i not in I];B=schur(B,I,J)
 return p,m,z
def psd(A):return inertia(A)[1]==0
def schur(A,I,J):
 B=sub(A,J,J)
 if not I or not J:return B
 E=sub(A,I,J)
 return add(B,mm(mm(tr(E),inv(sub(A,I,I))),E),-1)
def rank(A):
 B=[a[:]for a in A];k=0
 if not B:return 0
 for j in range(len(B[0])):
  p=next((i for i in range(k,len(B))if B[i][j]),None)
  if p is None:continue
  B[p],B[k]=B[k],B[p];x=B[k][j];B[k]=[a/x for a in B[k]]
  for i in range(k+1,len(B)):
   if B[i][j]:B[i]=vf(B[i],B[k],-B[i][j])
  k+=1
  if k==len(B):break
 return k
def edge(u,v):return tuple(sorted((u,v)))
def graph(n,edges):
 A=zeros(n,n)
 for (i,j),w in edges.items():
  if i<n:A[i][i]+=w
  if j<n:A[j][j]+=w
  if i<n and j<n:A[i][j]-=w;A[j][i]-=w
 return A
def potential_gradient(E,x):return [x[i]-x[j]for i,j in E]
def synthetic(n,E,M):
 p=list(range(n+1));par=[None]*n;w=[F(0)]*n
 def root(i):
  while p[i]!=i:i=p[i]
  return i
 for (i,j),we in sorted(E.items(),key=lambda z:(-z[1],z[0])):
  a,b=root(i),root(j)
  if a==b:continue
  if a==n or (b!=n and (M[a],-a)>(M[b],-b)):a,b=b,a
  assert a<n and par[a] is None
  p[a]=b;par[a]=b;w[a]=we
 Fm=zeros(n,n);paths=[]
 for i in range(n):
  j=i;path=[]
  while j is not None and j<n:
   Fm[i][j]=1;path.append(j);j=par[j]
  paths.append(path)
 s=[w[i]/M[i]for i in range(n)]
 for i,j in enumerate(par):
  if j is not None and j<n:
   assert M[i]<=M[j] and s[i]>=s[j];cnt['exact_parent_grade_inequalities']+=1
  for v in range(n):
   if Fm[v][i]:assert M[v]<=M[i]
 return par,w,s,Fm,paths
def eliminate(E,v):
 E0=dict(E);O=sorted(E0);ws={j if i==v else i:w for (i,j),w in E0.items()if v in (i,j)};d=sum(ws.values(),F(0));assert d>0
 for o in O:
  if v in o:del E0[o]
 for i,j in combinations(sorted(ws),2):
  k=edge(i,j);E0[k]=E0.get(k,F(0))+ws[i]*ws[j]/d
 Q=sorted(E0);ix={e:i for i,e in enumerate(Q)};T=zeros(len(O),len(Q))
 for l,(a,b) in enumerate(O):
  if v not in (a,b):T[l][ix[(a,b)]]=1;continue
  u=b if a==v else a;sgn=1 if a==v else -1
  for j,wj in ws.items():
   if j==u:continue
   T[l][ix[edge(j,u)]]+=sgn*(1 if j<u else -1)*wj/d
 # Unweighted gradient gauge; conjugation by sqrt(edge weights) gives actual lift.
 if Q:
  assert psd(add(diag([E0[q]for q in Q]),mm(mm(tr(T),diag([E[o]for o in O])),T),-1))
  cnt['exact_star_mesh_contraction_certificates']+=1
 return E0,T,O,Q,ws,d

def group(batches):
 E={}
 for batch in batches:
  for e,w in batch.items():E[e]=E.get(e,F(0))+w
 return E

def clamp(E,v,g):
 R={};rows=[]
 for (i,j),w in sorted(E.items()):
  a=g if i==v else i;b=g if j==v else j
  if a==b:rows.append(None);continue
  e=edge(a,b);R[e]=R.get(e,F(0))+w;rows.append((e,1 if a<b else -1))
 Q=sorted(R);ix={e:i for i,e in enumerate(Q)};T=zeros(len(E),len(Q))
 for k,row in enumerate(rows):
  if row:T[k][ix[row[0]]]=row[1]
 if Q:assert mm(mm(tr(T),diag([E[o]for o in sorted(E)])),T)==diag([R[q]for q in Q]);cnt['exact_low_clamp_isometries']+=1
 return R,T

def harmonic(E,n,H,bound):
 A=graph(n,E);v=[F(bound.get(i,0))for i in range(n)]+[F(bound.get(n,0))]
 if H:
  L=sub(A,H,H);assert inertia(L)==(len(H),0,0)
  rhs=[]
  for h in H:
   sm=F(0)
   for e,w in E.items():
    if h in e:
     j=e[1]if e[0]==h else e[0]
     if j not in H:sm+=w*v[j]
   rhs.append(sm)
  y=mv(inv(L),rhs)
  for h,z in zip(H,y):v[h]=z
 return v

def reduce_edges(E,high,low,g):
 R=dict(E)
 for v in low:R,_=clamp(R,v,g)
 for v in high:
  if any(v in e for e in R):R,*_=eliminate(R,v)
 return R

def merge_basis(E,n,H):
 # High-only graph, W/ground contracted; map grouped unweighted edge gauges to full.
 HH=set(H);groups={};raw=[]
 for i,j in sorted(E):
  a=i if i in HH else n;b=j if j in HH else n
  if a==b:raw.append(None);continue
  z=edge(a,b);groups[z]=groups.get(z,F(0))+E[(i,j)];raw.append((z,1 if a<b else -1))
 og=dict(groups);steps=[];cur=groups
 for v in H:
  nxt,T,O,Q,ws,d=eliminate(cur,v);u=[F((1 if v==a else -1) if v in (a,b)else 0)for a,b in O]
  # In unnormalized gradient gauge u has weighted squared norm d; orthogonal to harmonic image.
  assert all(q==0 for q in mv(tr(T),[cur[e]*x for e,x in zip(O,u)])) if Q else True
  assert sum((cur[e]*z*z for e,z in zip(O,u)),F(0))==d
  cnt['exact_incident_unit_orthogonality']+=1
  steps.append((T,u,d));cur=nxt
 assert not cur
 U=[];ds=[]
 for T,u,d in reversed(steps):
  # Column list in gradient-coordinate gauge.
  U=[u]+[mv(T,col)for col in U];ds=[d]+ds
 idx={e:i for i,e in enumerate(sorted(og))};cols=[]
 for z in U:cols.append([F(0) if r is None else r[1]*z[idx[r[0]]] for r in raw])
 # literal Gram equals diagonal d
 for i,u in enumerate(cols):
  for j,v in enumerate(cols):assert sum((E[e]*x*y for e,x,y in zip(sorted(E),u,v)),F(0))==(ds[i] if i==j else 0);cnt['exact_high_gradient_orthogonal_cells']+=1
 def project(g):
  r=[F(0)]*len(E)
  for d,col in zip(ds,cols):r=vf(r,col,sum((E[e]*a*b for e,a,b in zip(sorted(E),g,col)),F(0))/d)
  return r
 for h in H:
  z=[F(i==h)-F(j==h)for i,j in sorted(E)];assert project(z)==z;cnt['exact_high_gradient_range_entries']+=len(z)
 return project

def terminal_extension(E,n,H,W,v):
 S=set(H);p={i:i for i in H+[n]};adj=defaultdict(list);root_term={}
 def find(i):
  while p[i]!=i:i=p[i]
  return i
 for (i,j),w in sorted(E.items(),key=lambda z:(-z[1],z[0])):
  a=i if i in S else n;b=j if j in S else n
  if a==b or find(a)==find(b):continue
  p[find(a)]=find(b)
  if a==n:root_term[b]=i
  elif b==n:root_term[a]=j
  else:adj[a].append(b);adj[b].append(a)
 r=v[:];vis=set()
 for a,t in root_term.items():
  stack=[a];vis.add(a)
  while stack:
   u=stack.pop();r[u]=r[t]
   for z in adj[u]:
    if z not in vis:vis.add(z);stack.append(z)
 assert vis==S
 return potential_gradient(sorted(E),r)

def relround(x,bits=20):
 assert x>0
 e=x.numerator.bit_length()-x.denominator.bit_length()
 if x<p2(e):e-=1
 q=p2(e-bits+1);return q*round(x/q)

def dynamic_case(n,bags,parents,raw,M,centers,Pbound=p2(45),Qbound=p2(20)):
 g=n;E=group(raw);par,w,s,Fm,paths=synthetic(n,E,M);L0=graph(n,E);J=mm(mm(tr(Fm),diag(M)),Fm);K=mm(mm(tr(Fm),L0),Fm);allv=list(range(n));children=defaultdict(list)
 for i,p in enumerate(parents):
  if p is not None:children[p].append(i)
 def ancestor(i,j):
  while i is not None:
   if i==j:return True
   i=parents[i]
  return False
 desc={i:[j for j in allv if ancestor(j,i)]for i in allv}
 high=set();versions=[];cur=[None]*n;rounded=[None]*n
 def make(i):
  ch=[cur[j]for j in children[i]];batches=[('raw',i,raw[i])]+[('ver',k,versions[k][0])for k in ch]
  A=group([x[2]for x in batches]);O=sorted(A)
  if i in high:
   if any(i in e for e in A):R,T,*_=eliminate(A,i)
   else:R=A;T=eye(len(A))
  else:R,T=clamp(A,i,g)
  ix={z:j for j,z in enumerate(O)};maps=[]
  for typ,k,B in batches:maps.append((typ,k,[T[ix[e]]for e in sorted(B)],B))
  cur[i]=len(versions);versions.append((R,maps));cnt['actual_positive_response_versions']+=1
  # Direct symbolic-port oracle of this node's original subtree.
  inside=set(desc[i]);rawall=group([raw[j]for j in inside]);exact=reduce_edges(rawall,[j for j in inside if j in high],[j for j in inside if j not in high],g)
  assert exact==R;cnt['exact_symbolic_port_response_versions']+=1
  arred=group([{e:relround(w)for e,w in raw[i].items()}]+[rounded[j]for j in children[i]])
  arred={e:relround(w)for e,w in arred.items()}
  if i in high:
   if any(i in e for e in arred):arred,*_=eliminate(arred,i)
  else:arred,_=clamp(arred,i,g)
  arred={e:relround(w)for e,w in arred.items()};rounded[i]=arred
  assert set(arred)==set(R)
  for e,ww in R.items():assert F(15,16)*ww<=arred[e]<=F(17,16)*ww;cnt['actual_20bit_positive_response_edge_guards']+=1
 for i in range(n-1,-1,-1):make(i)
 inj=defaultdict(list);raw_ref={i:[F(0)]*len(raw[i])for i in allv};refs=defaultdict(list)
 def push_one(k,value,out):
  # independent recursive expansion, before shared topological sweep.
  for typ,i,T,Ei in versions[k][1]:
   z=mv(T,value)
   if typ=='raw':out[i]=vf(out[i],z)
   else:push_one(i,z,out)
 for c in centers:
  HH={i for i in allv if s[i]>c*Pbound};LL={i for i in allv if s[i]<c/Pbound};WW=[i for i in allv if i not in HH and i not in LL]
  assert high<=HH
  for v in sorted(HH-high):
   high.add(v);i=v
   while i is not None:make(i);i=parents[i]
  if not WW:continue
  sk=set()
  for v in WW:
   i=v
   while i is not None:sk.add(i);i=parents[i]
  # skeleton-edge ownership and skipped version injections
  contributions=[];owned=defaultdict(dict)
  for i in sorted(sk):
   for typ,j,B in [('raw',i,raw[i])]+[('ver',cur[k],versions[cur[k]][0])for k in children[i]if k not in sk]:
    for (a,b),ww in sorted(B.items()):
     x=g if a in LL else a;y=g if b in LL else b
     row=None if x==y else(edge(x,y),1 if x<y else -1)
     contributions.append((typ,j,(a,b),ww,row))
     if row:owned[i][row[0]]=owned[i].get(row[0],F(0))+ww
  V=group(list(owned.values()));hv=sorted(sk&HH);AV=graph(n,V);S=schur(AV,hv,WW);assert S==schur(graph(n,reduce_edges(E,sorted(HH),sorted(LL),g)),[],WW);cnt['exact_virtual_schur_cells']+=len(WW)**2
  # group threshold components and mass metric, physical normalized weak energy guard.
  members=defaultdict(list)
  for v in allv:
   j=v
   while j in HH:j=par[j]
   assert j is not None;members[j].append(v)
  md={u:sum((M[v]for v in vs),F(0))for u,vs in members.items()};groups=defaultdict(list);top={}
  for i in WW:
   j=i
   while par[j] in WW:j=par[j]
   r=par[j];assert r==g or r in LL;groups[r].append(i);top[i]=j
  comps=[];strong={};weak={}
  for r,us in groups.items():
   if r==g:continue
   th=c*M[r]/Qbound;ss=[u for u in us if w[top[u]]>=th];ww=[u for u in us if u not in ss];strong[r]=ss;weak[r]=ww
   comp={r};todo=[r]
   while todo:
    a=todo.pop()
    for (i,j),we in E.items():
     if we>=th and a in (i,j):
      v=j if i==a else i
      if v not in comp:comp.add(v);todo.append(v)
   assert set(ss)<=comp
   assert all(not comp&old for old in comps);comps.append(comp)
   if ss:cnt['actual_nonempty_strong_groups']+=1
   if ww:cnt['actual_nonempty_weak_groups']+=1
   mu=md[r]+sum((md[u]for u in us),F(0));v=[F(u in ww)for u in WW]
   assert qf(S,v)/(c*mu)<=F((n+len(E)+2)**5,Qbound);cnt['exact_weak_factor_energy_bounds']+=1
   # exact metric shear in physical rational potential coordinates for this group.
   ix=[u for u in ss+ww];d=[md[u]for u in ix];Bs=add(diag(d),[[x*y/mu for y in d]for x in d],-1);T=eye(len(ix));ms=md[r]+sum((md[u]for u in ss),F(0))
   for a in range(len(ss),len(ix)):
    for b in range(len(ss)):T[a][b]=md[ix[b]]/ms
   C=mm(mm(tr(T),Bs),T);ns=len(ss)
   for a in range(len(ix)):
    for b in range(len(ix)):
     target=(d[a]if a==b else F(0))-(d[a]*d[b]/ms if a<ns and b<ns else d[a]*d[b]/mu if a>=ns and b>=ns else 0)
     assert C[a][b]==target;cnt['exact_strong_weak_metric_shear_cells']+=1
  # Adding disjoint connected components to bags has bounded count; test actual path to roots.
  for bag in bags:
   assert sum(bool(set(bag)&comp)for comp in comps)<=len(bag);cnt['exact_strong_star_bag_overlap_controls']+=1
  # Positive separator cross bank on the local virtual graph. Test actual child flux through ports.
  for i in sk:
   bag=set(bags[i])-LL;SH=sorted(bag&HH&sk);SW=sorted(bag&set(WW));Z=[i]if i in WW else []
   A=schur(AV,[h for h in hv if h not in SH],WW+SH);nr=len(WW);R=sub(A,list(range(nr,nr+len(SH))),list(range(nr,nr+len(SH))));Ri=inv(R)if SH else []
   for ch in children[i]:
    if ch not in sk:continue
    inside=desc[ch];xset=[u for u in WW if u in inside];B=group([owned[j]for j in inside if j in sk]);ports=set(bags[ch])&bag;hi=[h for h in hv if h in inside]
    for a in sorted(ports):
     v=harmonic(B,n,hi,{a:F(1)})
     for u in xset:
      fl=sum((we*v[j if x==u else x]for (x,j),we in B.items()if u in (x,j)),F(0))
      assert fl>=0
      if a in SH:assert fl==-A[WW.index(u)][nr+SH.index(a)]
      if a in Z:assert fl==-A[WW.index(u)][WW.index(a)]
      cnt['exact_child_positive_port_flux_cells']+=1
   X=[u for u in WW if children[i] and u in desc[children[i][0]]];Y=[u for u in WW if len(children[i])>1 and u in desc[children[i][1]]]
   for u in X:
    for v in Y:
     iu,iv=WW.index(u),WW.index(v);bu=[-A[iu][nr+j]for j in range(len(SH))];bv=[-A[iv][nr+j]for j in range(len(SH))];assert A[iu][iv]==0
     assert -S[iu][iv]==(dot(bu,mv(Ri,bv))if SH else 0);cnt['exact_positive_separator_cross_cells']+=1
  # Positive ground flux gives row sums after elimination.
  vv=harmonic(V,n,hv,{g:F(1)})
  for k,u in enumerate(WW):
   q=sum((we*vv[j if i==u else i]for (i,j),we in V.items()if u in (i,j)),F(0));assert q==sum(S[k],F(0));cnt['exact_effective_ground_flux']+=1
  # Independent exact projection via high edge orthogonal basis vs direct harmonic.
  p={i:F((i*3+len(WW))%11-5,3)for i in WW};u=harmonic(V,n,hv,p);gv=potential_gradient(sorted(V),u);g0=terminal_extension(V,n,hv,WW,[p.get(i,F(0))for i in range(n)]+[F(0)]);project=merge_basis(V,n,hv)
  assert vf(g0,project(g0),-1)==gv
  norm0=sum((V[e]*z*z for e,z in zip(sorted(V),g0)),F(0));norm=sum((V[e]*z*z for e,z in zip(sorted(V),gv)),F(0));assert norm0<=max(1,len(V)*(n+1))*norm;cnt['exact_terminal_projection_entries']+=len(V)
  for i,t in enumerate(WW):
   base=[F(v==t)for v in range(n)]+[F(0)];gg=terminal_extension(V,n,hv,WW,base)
   for e,z in zip(sorted(V),gg):
    assert V[e]*z*z<=F(n+1)*S[i][i];cnt['exact_terminal_extension_single_row_bounds']+=1
  # Expand virtual gradients independently and also store shared DAG injections.
  mvg=dict(zip(sorted(V),gv));local={};out={i:[F(0)]*len(raw[i])for i in allv}
  for typ,j,e,ww,row in contributions:
   if (typ,j) not in local:
    R=raw[j]if typ=='raw'else versions[j][0];local[(typ,j)]={a:F(0)for a in R}
   # Each component edge occurs exactly once per version use in a window.
   local[(typ,j)][e]+=F(0)if row is None else row[1]*mvg[row[0]]
  actual=harmonic(E,n,sorted(HH),p)
  for (typ,j),vals in local.items():
   z=[vals[e]for e in sorted(vals)]
   if typ=='raw':out[j]=vf(out[j],z);refs[('raw',j)].append(z)
   else:push_one(j,z,out);refs[('ver',j)].append(z)
  for i in allv:
   assert out[i]==potential_gradient(sorted(raw[i]),actual);raw_ref[i]=vf(raw_ref[i],out[i]);cnt['exact_virtual_to_original_lift_entries']+=len(out[i])
  cnt['actual_virtual_windows']+=1
 # Aggregate DAG in one topological version sweep; weighted forward-transpose relation.
 out={i:[F(0)]*len(raw[i])for i in allv};ve={j:[F(0)]*len(v[0])for j,v in enumerate(versions)}
 for (typ,j),vecs in refs.items():
  for v in vecs:
   if typ=='raw':out[j]=vf(out[j],v)
   else:ve[j]=vf(ve[j],v)
 for j in range(len(versions)-1,-1,-1):
  for typ,i,T,B in versions[j][1]:
   z=mv(T,ve[j]);
   if typ=='raw':out[i]=vf(out[i],z)
   else:ve[i]=vf(ve[i],z)
 assert out==raw_ref;cnt['exact_shared_version_DAG_forward_controls']+=1
 rawtest={i:[F((i+q*7)%13-6,5)for q in range(len(raw[i]))]for i in allv};adj={}
 for j,(A,maps) in enumerate(versions):
  z=[F(0)]*len(A)
  for typ,i,T,B in maps:
   inp=rawtest[i]if typ=='raw'else adj[i];weighted=[B[e]*v for e,v in zip(sorted(B),inp)];trv=mv(tr(T),weighted)if T and A else [F(0)]*len(A);z=vf(z,trv)
  adj[j]=[x/A[e]for x,e in zip(z,sorted(A))]
 lhs=sum((dot(out[i],[raw[i][e]*x for e,x in zip(sorted(raw[i]),rawtest[i])])for i in allv),F(0));rhs=F(0)
 for (typ,j),vecs in refs.items():
  A=raw[j]if typ=='raw'else versions[j][0];v=rawtest[j]if typ=='raw'else adj[j];rhs+=sum((dot(z,[A[e]*x for e,x in zip(sorted(A),v)])for z in vecs),F(0))
 assert lhs==rhs;cnt['exact_shared_version_DAG_weighted_transpose_controls']+=1
 cnt['actual_bounded_treewidth_cases']+=1

RNG=random.Random(981204)
for rep in range(32):
 n=4+rep%6;bags=[[0]];parents=[None];raw=[{}for _ in range(n)];M=[p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,4)for _ in range(n)]
 # Each new bag chooses parent of lower index and a subset of its bag, introduces one vertex.
 for i in range(1,n):
  p=RNG.randrange(i);parents.append(p);s=RNG.sample(bags[p],RNG.randint(1,min(3,len(bags[p]))));bags.append(s+[i])
  for j in s:
   if RNG.randrange(7):raw[i][edge(i,j)]=p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,5)
 for i in range(n):
  if RNG.randrange(5)==0:raw[i][(i,n)]=p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,5)
 E=group(raw);_,_,s,_,_=synthetic(n,E,M);centers=sorted({p2(v.numerator.bit_length()-v.denominator.bit_length())for v in s if v},reverse=True)
 if centers:dynamic_case(n,bags,parents,raw,M,centers)
# Designed many-parent virtual high separators, including a high-degree star.
for exponent in (100,140,200):
 for mode in (0,1):
  n=11
  if mode==0:
   bags=[[0],[0,1],[0,2],[0,1,3],[0,1,4],[0,2,5],[0,2,6],[1,3,7],[1,4,8],[2,5,9],[2,6,10]]
   parents=[None,0,0,1,1,2,2,3,4,5,6]
  else:
   bags=[[0]]+[[0,i]for i in range(1,n)];parents=[None]+[0]*(n-1)
  raw=[{}for _ in range(n)]
  for i in range(1,n):
   for j in bags[i][:-1]:raw[i][edge(i,j)]=F((i+j)%5+1)
  raw[0][(0,n)]=F(1);raw[-1][(n-1,n)]=F(3)
  M=[p2(-exponent)]+[F(i%4+1)for i in range(1,n)]
  dynamic_case(n,bags,parents,raw,M,[p2(exponent),F(2),F(1),p2(-1)])
# Literal rational normalized whitening test with exact square roots.
# Choose orthogonal disjoint 1-coordinate u_s,u_w; 1-u_w²=(4/5)^2, and
# 1-u_s²/(1-u_w²)=(3/5)^2, hence u_w=3/5, u_s=16/25.
for q in (p2(-20),p2(-40),p2(-80)):
 us=F(16,25);uw=F(3,5);dw=1-uw*uw;B=add(eye(2),[[a*b for b in (us,uw)]for a in (us,uw)],-1);T=[[F(1),0],[uw*us/dw,F(1)]];Xs=diag([F(5,3),F(1)]);Xw=diag([F(5,3),F(5,4)]);X=mm(T,Xw)
 assert mm(mm(tr(X),B),X)==eye(2);delta=add(X,Xs,-1);assert delta[0]==[0,0]
 A=[[F(7),q],[F(-3),q/2]];R=mm(A,delta);assert sum((x*x for row in R for x in row),F(0))<=100*q*q;cnt['exact_factor_metric_relaxation_controls']+=1
print(json.dumps(dict(sorted(cnt.items())),indent=2,sort_keys=True))
