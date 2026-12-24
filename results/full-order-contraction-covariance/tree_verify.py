#!/usr/bin/env python3
from fractions import Fraction as F
from itertools import product, combinations
import random,json
rng=random.Random(631241)
def ids(d): return list(product(*[range(x) for x in d]))
def zeros(m,n):return [[F(0) for _ in range(n)] for _ in range(m)]
def eye(n):return [[F(i==j) for j in range(n)] for i in range(n)]
def transpose(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def add(A,B):return [[a+b for a,b in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(r,s)] for r,s in zip(A,B)]
def scale(A,t):return [[t*a for a in r] for r in A]
def trace(A):return sum(r[i] for i,r in enumerate(A))
def outer(x,y=None):
 if y is None:y=x
 return [[a*b for b in y] for a in x]
def frob(A):return sum(x*x for r in A for x in r)
def inv2(A):
 d=A[0][0]*A[1][1]-A[0][1]*A[1][0]
 return [[A[1][1]/d,-A[0][1]/d],[-A[1][0]/d,A[0][0]/d]]
def flat(A):return [a for r in A for a in r]
def psd(A):
 A=[r[:] for r in A]
 for i in range(len(A)):
  if A[i][i]<0:return False
  if A[i][i]==0:
   if any(A[j][i] for j in range(i+1,len(A))):return False
   continue
  for j in range(i+1,len(A)):
   for k in range(i+1,len(A)):
    A[j][k]-=A[j][i]*A[i][k]/A[i][i]
 return True

class Case:
 def __init__(self,edges,ext,tree):
  self.edges=edges+[(v,None) for v in ext]
  self.internal=len(edges); self.ext=list(range(len(edges),len(self.edges)))
  self.n=len(set(v for e in self.edges for v in e if v is not None))
  self.tree=tree
  self.labels=[tuple(i for i,e in enumerate(self.edges) if v in e) for v in range(self.n)]
  self.d=[2]*len(self.edges)
  self.states={v:ids([2]*len(self.labels[v])) for v in range(self.n)}
  self.data=[dict(zip(self.states[v],[F(rng.randrange(-2,3)) for _ in self.states[v]])) for v in range(self.n)]
  self.subtrees={}
  def go(t):
   s={t} if isinstance(t,int) else go(t[0])|go(t[1])
   self.subtrees[t]=s;return s
  assert go(tree)==set(range(self.n))
  self.nodes=list(self.subtrees)
  self.a={t:F(rng.randrange(1,4),16) for t in self.nodes if t!=tree}
  self.W=add(outer([F(rng.randrange(-2,3)) for _ in ids([2]*len(self.ext))]),outer([F(rng.randrange(-2,3)) for _ in ids([2]*len(self.ext))]))
 def boundary(self,U):
  return tuple(i for i,(l,r) in enumerate(self.edges) if (l in U)!=(r in U))
 def state(self,L):return ids([2]*len(L))
 def set_gauges(self,which):
  self.g=[]
  for j in range(self.internal):
   # Geodesic H(t)=C^T diag(16^t,16^-t) C, S(t)=diag(4^t,4^-t) C.
   C=[[F(1),F((j%3)-1)],[F((j+1)%2),F(1+((j%3)-1)*((j+1)%2))]]
   p=2**which
   S=mul([[F(p),F(0)],[F(0),F(1,p)]],C)
   self.g.append(S)
  self.T=[]
  for v in range(self.n):
   B=self.labels[v]; t=self.data[v].copy()
   for i,e in enumerate(B):
    if e>=self.internal:continue
    M=self.g[e] if self.edges[e][0]==v else transpose(inv2(self.g[e]))
    t0=t;t={}
    for s in self.states[v]:
     t[s]=sum(M[s[i]][k]*t0[s[:i]+(k,)+s[i+1:]] for k in range(2))
   self.T.append(t)
 def conmap(self,t):
  L,R=t; I=self.boundary(self.subtrees[L]); J=self.boundary(self.subtrees[R]); K=self.boundary(self.subtrees[t])
  common=tuple(x for x in I if x in J)
  statesI=self.state(I);statesJ=self.state(J);statesK=self.state(K)
  si={u:i for i,u in enumerate(statesI)};sj={u:i for i,u in enumerate(statesJ)}
  bank=[]
  for u in statesK:
   b=[]
   a=dict(zip(K,u))
   for w in self.state(common):
    a.update(zip(common,w))
    b.append((si[tuple(a[x] for x in I)],sj[tuple(a[x] for x in J)]))
   bank.append(b)
  return bank
 def contract_mom(self,P,Q,bank):
  M=zeros(len(bank),len(bank))
  for i,b in enumerate(bank):
   for j,c in enumerate(bank):
    M[i][j]=sum(P[x][u]*Q[y][v] for x,y in b for u,v in c)
  return M
 def dynamic(self,resetmask=None):
  # full M, p and subtraction-free covariance recursion
  def rec(t):
   if isinstance(t,int):
    p=[self.T[t][s] for s in self.state(self.labels[t])]
    return outer(p),p,zeros(len(p),len(p))
   L,R=t
   P,x,C=rec(L);Q,y,D=rec(R)
   ax=self.a[L];ay=self.a[R]
   bank=self.conmap(t)
   out=[sum(x[i]*y[j] for i,j in b) for b in bank]
   if resetmask is not None:
    if L in resetmask:P=scale(eye(len(x)),ax*trace(P))
    if R in resetmask:Q=scale(eye(len(y)),ay*trace(Q))
    return self.contract_mom(P,Q,bank),out,None
   u=scale(eye(len(x)),ax*trace(P));v=scale(eye(len(y)),ay*trace(Q))
   M=self.contract_mom(add(P,u),add(Q,v),bank)
   C=add(C,u);D=add(D,v)
   E=add(add(self.contract_mom(C,outer(y),bank),self.contract_mom(outer(x),D,bank)),self.contract_mom(C,D,bank))
   assert E==sub(M,outer(out)) and psd(E)
   return M,out,E
  return rec(self.tree)
 def layer(self,t,children,weight):
  # independent direct retained-vertex network + white hole deltas
  U=self.subtrees[t]
  holes=[self.subtrees[u] for u in children]
  R=U-set().union(*holes) if holes else U
  labelsexp=self.boundary(R)
  inside=tuple(i for i,(v,w) in enumerate(self.edges) if v in R and w in R)
  vals={}
  for s in self.state(labelsexp):
   val=F(0);a=dict(zip(labelsexp,s))
   for u in self.state(inside):
    a.update(zip(inside,u))
    y=F(1)
    for v in R:y*=self.T[v][tuple(a[i] for i in self.labels[v])]
    val+=y
   vals[s]=val
  B=self.boundary(U)
  white=[i for i in B if i not in labelsexp]
  bridge=[i for i in labelsexp if i not in B]
  factor=1
  for i,(v,w) in enumerate(self.edges):
   if any(v in h and w in h for h in holes):continue
   if v in U and w in U and v not in R and w not in R:factor*=2
  total=F(0);statesB=self.state(B)
  for j,s in enumerate(statesB):
   x=dict(zip(B,s))
   for k,u in enumerate(statesB):
    if not weight[j][k]:continue
    y=dict(zip(B,u))
    if any(x[i]!=y[i] for i in white):continue
    for b in self.state(bridge):
     x.update(zip(bridge,b));y.update(zip(bridge,b))
     total+=weight[j][k]*vals[tuple(x[i] for i in labelsexp)]*vals[tuple(y[i] for i in labelsexp)]
  return factor*total
 def layer_term(self,resetmask,W):
  selected=resetmask|{self.tree}
  def rec(t):
   U=self.subtrees[t]
   descendants=[v for v in selected if self.subtrees[v]<U]
   children=[v for v in descendants if not any(self.subtrees[v]<self.subtrees[w] for w in descendants)]
   wt=W if t==self.tree else eye(len(self.state(self.boundary(U))))
   x=self.layer(t,children,wt)
   for v in children:x*=self.a[v]*rec(v)
   return x
  return rec(self.tree)

def fmt(x):return str(x.numerator)+"/"+str(x.denominator)

edges=[(0,1),(0,2),(0,3)];ext=[0,1,2,3]
trees=[((0,1),(2,3)),(0,(1,(2,3))),((0,2),(1,3)),((0,3),(1,2))]
# All have 4 open dimensions; full covariance requires 16x16, feasible.
covs=meanchecks=traces=localchecks=0
def modify(T,v,e,M,labels,states):
 R=[x.copy() for x in T]
 i=labels[v].index(e)
 R[v]={s:sum(M[s[i]][k]*T[v][s[:i]+(k,)+s[i+1:]] for k in range(2)) for s in states[v]}
 return R
def apply_edge(T,e,S,C):
 u,v=C.edges[e]
 R=modify(T,u,e,S,C.labels,C.states)
 return modify(R,v,e,transpose(inv2(S)),C.labels,C.states)
for trial in range(2):
 C0=Case(edges,ext,trees[0])
 T=[t.copy() for t in C0.data]
 # leaf1 dead coordinate -> center live slice restricts edge1 -> leaf2 dead.
 T[1]={s:(F(1+trial+s[-1]) if s[0]==0 else F(0)) for s in C0.states[1]}
 for s in C0.states[0]:
  if s[0]==0:
   T[0][s]=F((1+s[-1])*(1+s[2]) if s[1]==0 else 0)
 for t in (2,3):
  T[t]={s:F(1+s[0]+2*s[-1]+trial*s[0]*s[-1]) for s in C0.states[t]}
 # rank defect induced on edge1, then on edge2 (center live slice factors in edge2).
 start=T
 # Validate pruning at leaf1 and induced at central edge1: coordinate scaling directly.
 histories=[start]
 for i in (0,1):
  u,v=C0.edges[i];dead_at=v if i==0 else u;other=u if i==0 else v
  ix=C0.labels[dead_at].index(i)
  assert all(not x for s,x in T[dead_at].items() if s[ix]==1);localchecks+=1
  oi=C0.labels[other].index(i)
  for t in (F(1,2),F(1,8),F(0)):
   R=[r.copy() for r in T]
   R[other]={s:x*(t if s[oi]==1 else 1) for s,x in T[other].items()}
   histories.append(R)
  T=R
 # Additional rank-one support on center's edge2 is (1,2), noncoordinate.
 # rotate rationally only for a separate covariance invariance test.
 Q=[[F(3,5),F(4,5)],[F(-4,5),F(3,5)]]
 histories.append(apply_edge(T,2,Q,C0))
 for tree in trees:
  C=Case(edges,ext,tree);prev=None;ref=None
  for i,R in enumerate(histories):
   C.T=R
   M,p,V=C.dynamic()
   if ref is None:ref=p
   assert p==ref;meanchecks+=1
   if prev is not None:
    assert psd(sub(prev,V)),(trial,tree,i)
    if i==len(histories)-1:assert prev==V
    covs+=1
   prev=V
 # Different finite gauges of the same original network, same exact product.
 for e in range(3):
  S=[[F(1+trial),F(1)],[F(1),F(2+trial)]]
  C0.T=start;_,p,_=C0.dynamic()
  C0.T=apply_edge(start,e,S,C0);_,p1,_=C0.dynamic()
  assert p==p1;meanchecks+=1
for _ in range(40):
 while True:
  S=[[F(rng.randrange(-3,4)) for i in range(2)] for j in range(2)]
  T=[[F(rng.randrange(-3,4)) for i in range(2)] for j in range(2)]
  if S[0][0]*S[1][1]!=S[0][1]*S[1][0] and T[0][0]*T[1][1]!=T[0][1]*T[1][0]:break
 A=mul(S,transpose(T));B=mul(mul(transpose(inv2(S)),[[F(2),F(0)],[F(0),F(-1)]]),inv2(T))
 P=mul(transpose(A),B)
 assert trace(P)==1 and trace(mul(P,P))==5 and frob(A)*frob(B)>=frob(P)>=5
 traces+=1
print(json.dumps(dict(joint_covariance_monotonicity=covs,exact_means=meanchecks,rank_deficiency_witnesses=localchecks,cyclic_invariant_gauges=traces),sort_keys=True,indent=2))
