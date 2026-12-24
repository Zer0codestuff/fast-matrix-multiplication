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
fixtures=[
 ([(0,1),(1,2),(2,3)],[0,3],((0,2),(1,3))),
 ([(0,1),(1,2),(2,3),(3,0)],[0,2],((0,1),(2,3))),
 ([(0,1),(0,1),(1,2),(2,3),(3,0)],[1,3],(0,(2,(1,3)))),
 ([(0,1),(2,3)],[0,3],((0,2),(1,3))),
 ([(0,1),(1,2),(2,3),(3,4),(4,0)],[0,4],((0,1),(2,(3,4)))),
 ([(0,1),(1,2),(2,3),(0,3)],[1,1],((0,3),(1,2))),
]
terms=geo=rec_checks=0;summary=[]
for args in fixtures:
 C=Case(*args); totF=[]
 for w in (0,1,2):
  C.set_gauges(w)
  M,p,V=C.dynamic()
  loss=trace(mul(C.W,V));assert loss>=0
  mono=F(0)
  if w==1:
   N=[t for t in C.nodes if t!=C.tree]
   for bits in product((0,1),repeat=len(N)):
    J={t for t,b in zip(N,bits) if b}
    A,_,_=C.dynamic(J)
    v=trace(mul(C.W,A))
    v2=C.layer_term(J,C.W)
    assert v==v2 and v>=0,(args,J,v,v2)
    if J:mono+=v
    terms+=1
   assert mono==loss
  totF.append(loss);rec_checks+=1
 assert totF[1]**2<=totF[0]*totF[2]
 geo+=1;summary.append([fmt(v) for v in totF])

def rotate_Q(n,signs):
 Q=eye(1) if n==1 else [[F(3,5),F(4,5)],[F(-4,5),F(3,5)]]
 return mul([[F(signs[i] if i==j else 0) for j in range(n)] for i in range(n)],Q)
def range_sr(T,b,block):
 r=2**(b-1)-2
 f=flat(T);data=[]
 for s in range(0,len(f),block):
  vals=f[s:s+block]
  mx=max(abs(x) for x in vals)
  if mx==0:step=F(1)
  else:
   step=F(1)
   while step*r<mx:step*=2
   while step*r>=2*mx:step/=2
  for t in vals:
   z=t//step;v=t-z*step
   data.append(([(z*step,1-v/step),((z+1)*step,v/step)],v*(step-v)))
 return data
def reshape(v,m,n):
 return [v[i*n:(i+1)*n] for i in range(m)]
def direct_coin(X,Y,U,V,Z,b,block,exhaustive):
 m=len(X);k=len(Y);n=len(Y[0])
 Xr=mul(mul(transpose(U),X),V);Yr=mul(mul(transpose(V),Y),Z)
 dx=range_sr(Xr,b,block);dy=range_sr(Yr,b,block)
 B=zeros(m*n,m*n);mean=flat(mul(X,Y))
 # covariance via linear image of independent entry errors
 for i in range(m):
  for l in range(k):
   e=zeros(m,k);e[i][l]=1
   v=flat(mul(mul(U,mul(e,Yr)),transpose(Z)))
   B=add(B,scale(outer(v),dx[i*k+l][1]))
 for l in range(k):
  for j in range(n):
   f=zeros(k,n);f[l][j]=1
   v=flat(mul(mul(U,mul(Xr,f)),transpose(Z)))
   B=add(B,scale(outer(v),dy[l*n+j][1]))
 for i,l,j in product(range(m),range(k),range(n)):
  z=zeros(m,n);z[i][j]=1
  v=flat(mul(mul(U,z),transpose(Z)))
  B=add(B,scale(outer(v),dx[i*k+l][1]*dy[l*n+j][1]))
 atoms=0
 if exhaustive:
  BA=zeros(m*n,m*n);ma=[F(0)]*(m*n);p0=F(0)
  for a in product(*[t[0] for t in dx+dy]):
   prob=F(1)
   for x,p in a:prob*=p
   if prob==0:continue
   x=reshape([z[0] for z in a[:m*k]],m,k)
   y=reshape([z[0] for z in a[m*k:]],k,n)
   f=flat(mul(mul(U,mul(x,y)),transpose(Z)))
   p0+=prob;ma=[x+prob*y for x,y in zip(ma,f)]
   BA=add(BA,scale(outer([i-j for i,j in zip(f,mean)]),prob));atoms+=1
  assert p0==1 and ma==mean and BA==B
 return B,atoms
def ideal_cov(X,Y,b):
 m=len(X);k=len(Y);n=len(Y[0]);r=2**(b-1)-2
 tx=frob(X)/(12*m*k*r*r);ty=frob(Y)/(12*k*n*r*r)
 C=scale(eye(m*n),k*tx*ty)
 for i,l in product(range(m),range(k)):
  z=zeros(m,k);z[i][l]=1
  C=add(C,scale(outer(flat(mul(z,Y))),tx))
 for l,j in product(range(k),range(n)):
  z=zeros(k,n);z[l][j]=1
  C=add(C,scale(outer(flat(mul(X,z))),ty))
 return C
coin_atoms=rotations=full_cov_checks=0
for m,k,n in [(2,2,1),(1,2,2),(2,2,2),(2,1,2)]:
 for trial in range(2):
  X=[[F(rng.randrange(-9,10),7) for _ in range(k)] for _ in range(m)]
  Y=[[F(rng.randrange(-9,10),11) for _ in range(n)] for _ in range(k)]
  block=2+trial;A=zeros(m*n,m*n);count=0
  for ss in product((-1,1),repeat=m+k+n):
   U=rotate_Q(m,ss[:m]);V=rotate_Q(k,ss[m:m+k]);Z=rotate_Q(n,ss[m+k:])
   C,atoms=direct_coin(X,Y,U,V,Z,20,block,trial==0 and m*n==2)
   A=add(A,C);coin_atoms+=atoms;count+=1;rotations+=1
  assert psd(sub(ideal_cov(X,Y,3),scale(A,F(1,count))))
  full_cov_checks+=1
print(json.dumps(dict(tree_cases=len(fixtures),full_recursions=rec_checks,independent_reset_terms=terms,noncommuting_geodesic_checks=geo,actual_coin_atoms=coin_atoms,shared_sign_frames=rotations,full_covariance_comparisons=full_cov_checks,weighted_loss_fixtures=summary),sort_keys=True,indent=2))
