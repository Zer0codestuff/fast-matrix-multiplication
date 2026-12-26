#!/usr/bin/env python3
"""Exact finite rational controls; no production FMM or treewidth implementation."""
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
 # nonground chords must not cross.
 chords=[edge(i,j)for i,j in enumerate(par)if j is not None and j<n]
 for (a,b),(c,d) in combinations(chords,2):
  assert not (a<c<b<d or c<a<d<b);cnt['exact_noncrossing_chord_pairs']+=1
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
def relround(x,bits=18):
 assert x>0
 e=x.numerator.bit_length()-x.denominator.bit_length()
 if x<p2(e):e-=1
 q=p2(e-bits+1);return q*round(x/q)
def positive_rounding_control(n,E,order,stages):
 actual={e:relround(w)for e,w in E.items()};guard=F(1,16)
 for k,v in enumerate(order):
  actual,_,_,_,_,_=eliminate(actual,v)
  actual={e:relround(w)for e,w in actual.items()}
  ref=stages[k+1];assert set(actual)==set(ref)
  for e,w in ref.items():
   assert (1-guard)*w<=actual[e]<=(1+guard)*w
   cnt['actual_positive_grid_stage_weight_guards']+=1

def history_control(n,M,par,order,right_coeff,right_total):
 # The merge history used by the algorithm; potential gauge for the sqrt-mass
 # normalized map. Check actual recorded node injections and weighted adjoint.
 roots=list(range(n+1));current=list(range(n+1));children={};leaves={i:(i,)for i in range(n+1)};mass={i:(M[i]if i<n else F(0))for i in range(n+1)};idx=n+1
 def find(i):
  while roots[i]!=i:i=roots[i]
  return i
 for v in order:
  a,b=find(v),find(par[v]);assert a!=b
  x,y=current[a],current[b];children[idx]=(x,y);leaves[idx]=tuple(sorted(leaves[x]+leaves[y]));mass[idx]=mass[x]+mass[y]
  roots[a]=b;current[b]=idx;idx+=1
 pos={vs:i for i,vs in leaves.items()};vals=[F(0)]*idx
 for vs,q in right_coeff.items():vals[pos[tuple(sorted(vs))]]+=q
 injected=vals[:]
 for i in range(idx-1,n,-1):
  if i not in children:continue
  for j in children[i]:vals[j]+=vals[i]
 assert vals[:n]==right_total
 x=[F((i*11+3)%19-9,7)for i in range(n)]+[F(0)];up=[F(0)]*idx
 for i in range(n):up[i]=M[i]*x[i]
 for i in range(n+1,idx):up[i]=sum((up[j]for j in children[i]),F(0))
 assert dot(up,injected)==dot([x[i]*M[i]for i in range(n)],right_total)
 cnt['actual_merge_history_forward_transpose_controls']+=1
 cnt['actual_merge_history_node_updates']+=len(children)

def mat_embed(n,W,H,L,K,J,Fm):
 R=zeros(n,len(W));P=zeros(n,len(W))
 for i,k in enumerate(W):R[k][i]=P[k][i]=1
 if L:
  Q=sc(mm(inv(sub(J,L,L)),sub(J,L,W)),-1)
  for i,k in enumerate(L):R[k]=Q[i]
 if H:
  Q=sc(mm(inv(sub(K,H,H)),sub(K,H,W)),-1)
  for i,k in enumerate(H):P[k]=Q[i]
 return R,P,mm(Fm,R),mm(Fm,P)
def test(n,E,M,centers,exacts=None,Pbound=p2(50)):
 par,w,s,Fm,paths=synthetic(n,E,M);L0=graph(n,E);J=mm(mm(tr(Fm),diag(M)),Fm);K=mm(mm(tr(Fm),L0),Fm);allv=list(range(n));N=n+len(E)+2
 assert psd(add(J,sc(diag(M),F(1,N**3)),-1)) and psd(add(sc(diag(M),N**3),J,-1))
 assert psd(add(K,sc(diag(w),F(1,N**4)),-1)) and psd(add(sc(diag(w),N**4),K,-1));cnt['exact_scaled_forest_bounds']+=4
 order=sorted([i for i in allv if w[i]],key=lambda i:(-s[i],-len(paths[i]),i));stages=[dict(E)];steps=[];current=dict(E)
 for v in order:
  nxt,T,O,Q,ws,d=eliminate(current,v)
  # Exact actual harmonic extension on a nontrivial independent potential.
  x=[F((i*7+3)%11-5,3)for i in range(n)]+[F(0)];x[v]=sum((ww*x[u]for u,ww in ws.items()),F(0))/d
  G=potential_gradient(O,x);g=potential_gradient(Q,x);assert mv(T,g)==G
  assert sum((current[e]*z*z for e,z in zip(O,G)),F(0))==sum((nxt[e]*z*z for e,z in zip(Q,g)),F(0));cnt['exact_harmonic_edge_lifts']+=len(G)
  steps.append((T,O,Q));stages.append(nxt);current=nxt
 injections=defaultdict(list);right_total=[F(0)]*n;right_coeff=defaultdict(F);ref_left=[F(0)]*len(E)
 for c in centers:
  H=[i for i in allv if s[i]>c*Pbound];L=[i for i in allv if s[i]<c/Pbound];W=[i for i in allv if i not in H and i not in L]
  if not W:continue
  k=len(H);assert set(H)==set(order[:k]);stage=stages[k];K0=schur(K,H,W);J0=schur(J,L,W)
  # two exterior model bounds, exact signed inertia on actual pencil.
  I=H+L;delta=F(1,16)
  for t in (c,c*F(3,2)):
   A=add(sc(K,1/t),J,-1);ih=inertia(sub(A,I,I));assert ih==(len(H),len(L),0)
   SA=schur(A,I,W);lo=add(sc(K0,(1-delta)/t),sc(J0,1+delta),-1);hi=add(sc(K0,(1+delta)/t),sc(J0,1-delta),-1)
   assert psd(add(SA,lo,-1))and psd(add(hi,SA,-1));cnt['exact_signed_window_schur_bounds']+=2
   assert inertia(A)[0]==len(H)+inertia(SA)[0];cnt['exact_inertia_offsets']+=1
  # Actual retained energy from high path elimination, low fixed zero.
  AW=sub(graph(n,stage),W,W);FW=sub(Fm,W,W);assert mm(mm(tr(FW),AW),FW)==K0;cnt['exact_energy_schur_cells']+=len(W)**2
  # High-component history membership, centered mass metric, physical map.
  high=set(H);groups=defaultdict(list);members=defaultdict(list)
  for v in allv:
   u=v
   while u in high:u=par[u]
   if u is not None:members[u].append(v)
  md={u:sum((M[v]for v in vs),F(0))for u,vs in members.items()}
  for u in W:
   r=par[u]
   while r in W:r=par[r]
   assert r==n or r in L;groups[r].append(u)
  B=diag([md[u]for u in W]);vpos={u:i for i,u in enumerate(W)}
  for r,us in groups.items():
   if r==n:continue
   mu=md[r]+sum((md[u]for u in us),F(0));assert mu<=n*M[r]
   for a in us:
    for b in us:B[vpos[a]][vpos[b]]-=md[a]*md[b]/mu
  assert mm(mm(tr(FW),B),FW)==J0;cnt['exact_centered_mass_metric_cells']+=len(W)**2
  R,P,Er,El=mat_embed(n,W,H,L,K,J,Fm)
  assert mm(mm(tr(Er),diag(M)),Er)==J0 and mm(mm(tr(El),L0),El)==K0;cnt['exact_paired_embedding_cells']+=2*len(W)**2
  zc=[F((v*3+k)%13-6,5)for v in W];vW=mv(FW,zc);vc={u:x for u,x in zip(W,vW)};rp=[F(0)]*n
  for r,us in groups.items():
   mean=F(0) if r==n else sum((md[u]*vc[u]for u in us),F(0))/(md[r]+sum((md[u]for u in us),F(0)))
   if r!=n:
    for j in members[r]:rp[j]-=mean
    right_coeff[tuple(members[r])]-=mean
   for u in us:
    val=vc[u]-mean
    for j in members[u]:rp[j]+=val
    right_coeff[tuple(members[u])]+=val
  assert rp==mv(Er,zc);cnt['exact_right_center_scatter_entries']+=n;right_total=vf(right_total,rp)
  x=[F(0)]*(n+1)
  for u,xx in vc.items():x[u]=xx
  gg=potential_gradient(sorted(stage),x);injections[k].append(gg);ind=gg
  for j in range(k-1,-1,-1):ind=mv(steps[j][0],ind)
  px=mv(El,zc)+[F(0)];assert ind==potential_gradient(sorted(E),px);cnt['exact_left_window_lift_entries']+=len(ind)
  ref_left=vf(ref_left,ind)
  # Actual group-star splitting gives bounded-rank differences on any small separator.
  ux=eye(len(W));gindex={r:n+1+j for j,r in enumerate(groups)};allnodes=set(W)|set(gindex.values());adj={i:set()for i in allnodes}
  for i,j in sorted(stage):
   if i in W and j in W:adj[i].add(j);adj[j].add(i)
  for r,us in groups.items():
   for u in us:
    adj[u].add(gindex[r]);adj[gindex[r]].add(u)
    for v in us:ux[vpos[u]][vpos[v]]+=F((u+1)*(v+1),n*n+1)
  for sep in ([],list(sorted(allnodes))[:1],list(sorted(allnodes,reverse=True))[:2]):
   rem=allnodes-set(sep);parts=[]
   while rem:
    comp={next(iter(rem))};todo=list(comp);rem-=comp
    while todo:
     u=todo.pop()
     for v in adj[u]&rem:rem.remove(v);comp.add(v);todo.append(v)
    parts.append(comp)
   parts.append(set(sep));lab={u:j for j,part in enumerate(parts)for u in part};Ab=[[AW[i][j] if lab[u]==lab[v] else F(0)for j,v in enumerate(W)]for i,u in enumerate(W)];Xb=[[ux[i][j]if lab[u]==lab[v]else F(0)for j,v in enumerate(W)]for i,u in enumerate(W)]
   assert rank(add(AW,Ab,-1))<=2*len(set(sep)&set(W));dx=add(ux,Xb,-1);assert rank(dx)<=2*len(sep)
   Ka=mm(mm(ux,AW),ux);Kb=mm(mm(Xb,Ab),Xb);assert rank(add(Ka,Kb,-1))<=2*len(sep)+2*rank(dx);cnt['exact_separator_whitening_rank_controls']+=1
   # Literal four-term identity (7).
   rr=mm(mm(ux,add(AW,Ab,-1)),ux);rr=add(rr,mm(mm(dx,Ab),Xb));rr=add(rr,mm(mm(Xb,Ab),dx));rr=add(rr,mm(mm(dx,Ab),dx));assert rr==add(Ka,Kb,-1);cnt['exact_separator_update_cells']+=len(W)**2
  if exacts is not None and c==1:
   x=exacts;t=F(1);assert mv(L0,x)==mv(diag(M),x)
   z=mv(inv(Fm),x);v=sub([z], [0],W)[0];xr=mv(Er,v);xl=mv(El,v);norm=qf(diag(M),x)
   assert qf(diag(M),vf(x,xr,-1))<=delta*delta*norm
   assert qf(L0,vf(x,xl,-1))<=delta*delta*norm
   rr=mv(add(sc(K0,1/t),J0,-1),v);assert qf(inv(add(sc(K0,1/t),J0)),rr)<=delta*delta*norm
   cnt['actual_exact_eigenpair_two_angle_and_weighted_residual']+=3
  cnt['actual_nonempty_windows']+=1
 # Aggregate shared stage sweep.
 cur=[F(0)]*len(stages[-1]);
 for k in range(len(stages)-1,-1,-1):
  for g in injections[k]:cur=vf(cur,g)
  if k:cur=mv(steps[k-1][0],cur)
 assert cur==ref_left;cnt['exact_aggregate_reverse_edge_entries']+=len(cur)
 x=[F((i*5)%9-4,7)for i in range(len(E))];v=x[:];d0=dot(cur,[E[e]*xx for e,xx in zip(sorted(E),x)]);dz=F(0)
 for k,stage in enumerate(stages):
  Q=sorted(stage)
  for g in injections[k]:dz+=dot(g,[stage[e]*xx for e,xx in zip(Q,v)])
  if k<len(steps):
   T,O,Q=steps[k];v=mv(tr(T),[stage[e]*xx for e,xx in zip(O,v)]);v=[z/stages[k+1][e]for e,z in zip(Q,v)]
 assert dz==d0;cnt['exact_aggregate_weighted_transpose_controls']+=1
 # An implicit node bank of high components (laminar across monotone sweep).
 sets=[set(q)for q in right_coeff]
 for a,b in combinations(sets,2):assert not a&b or a<=b or b<=a
 rr=[F(0)]*n
 for vs,co in right_coeff.items():
  for i in vs:rr[i]+=co
 assert rr==right_total;cnt['exact_aggregate_right_history_entries']+=n
 positive_rounding_control(n,E,order,stages)
 history_control(n,M,par,order,right_coeff,right_total)
 cnt['actual_path_cases']+=1
RNG=random.Random(20261226)
for rep in range(36):
 n=4+rep%5;E={};M=[p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,4)for _ in range(n)]
 for i in range(n-1):
  if RNG.randrange(9):E[(i,i+1)]=p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,5)
 for i in range(n):
  if RNG.randrange(4)==0:E[(i,n)]=p2(RNG.choice([-120,-60,0,60,120]))*RNG.randint(1,5)
 # Choose centers from actual grade binades.
 par,w,s,Fm,_=synthetic(n,E,M);centers=sorted({p2(v.numerator.bit_length()-v.denominator.bit_length())for v in s if v},reverse=True)
 if centers:test(n,E,M,centers)
for e in (100,140,200,300):
 n=4;x=[F(1),F(2),-p2(-e),F(1)];E={(0,1):p2(e),(1,2):F(1),(2,3):F(1),(0,n):p2(e)+p2(-e)};LX=mv(graph(n,E),x);M=[h/v for h,v in zip(LX,x)];assert min(M)>0
 test(n,E,M,[p2(0),p2(1)],exacts=x)
# Actual rational bidiagonal gauge and ordinary prefix Cholesky identities.
for rep in range(40):
 n=2+rep%7;a=[p2(RNG.randint(-40,40))*RNG.randint(1,7)for _ in range(n)];b=[p2(RNG.randint(-40,40))*RNG.randint(1,7)for _ in range(n-1)];k=[F(1)]
 for i in range(n-1):k.append(k[-1]*a[i]/b[i])
 ka=[v*(1+p2(-20)*RNG.randint(-2,2))for v in k];w=[a[i]*ka[i]for i in range(n)];bl=[w[i]/ka[i+1]for i in range(n-1)]
 rr=[F(1)];ll=[]
 for i in range(n):
  ll.append(F(1)/rr[i]);
  if i<n-1:rr.append(bl[i]/(b[i]*ll[-1]))
 assert all(abs(q-1)<p2(-12)for q in rr+ll)
 B=zeros(n,n);BB=zeros(n,n)
 for i in range(n):
  B[i][i]=BB[i][i]=a[i]
  if i<n-1:B[i][i+1]=-b[i];BB[i][i+1]=-bl[i]
 assert mm(mm(diag(ll),B),diag(rr))==BB;cnt['exact_bidiagonal_gauge_cells']+=n*n
 A=mm(tr(B),B);dm,dc=F(0),F(1)
 for i in range(n):
  dn=A[i][i]*dc-(A[i-1][i]**2*dm if i else 0);assert dn/dc==a[i]**2;dm,dc=dc,dn;cnt['exact_cholesky_transfer_ratios']+=1
 # twice-grounded chain left zero flow (weights squares, rational gauge).
 wq=[RNG.randint(1,8) for _ in range(n+1)];T=zeros(n+1,n);T[0][0]=wq[0]
 for i in range(n-1):T[i+1][i]=-wq[i+1];T[i+1][i+1]=wq[i+1]
 T[n][n-1]=-wq[n];v=[F(1,h)for h in wq];assert mv(tr(T),v)==[0]*n and rank(T)==n;cnt['exact_left_zero_path_controls']+=1
print(json.dumps(dict(sorted(cnt.items())),indent=2,sort_keys=True))
