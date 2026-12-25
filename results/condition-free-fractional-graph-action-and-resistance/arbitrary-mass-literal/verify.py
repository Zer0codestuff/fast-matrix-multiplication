#!/usr/bin/env python3
from fractions import Fraction as F
from random import Random
import json
class DSU:
 def __init__(self,n,centers=()):self.p=list(range(n));self.c=[i if i in centers else -1 for i in range(n)]
 def root(self,i):
  while self.p[i]!=i:i=self.p[i]
  return i
 def join(self,a,b):
  a,b=self.root(a),self.root(b)
  if a==b:return True
  if self.c[a]>=0 and self.c[b]>=0:return False
  self.p[a]=b;self.c[b]=max(self.c[a],self.c[b]);return True
 def label(self,i):return self.c[self.root(i)]
def quotient(par,weights,low,centers,pre=()):
 n=len(par);ds=DSU(n,centers);accepted=set();edges=sorted((i for i in low if par[i]>=0),key=lambda i:(-weights[i],i))
 for i in pre:
  assert i in edges and ds.join(i,par[i]);accepted.add(i)
 for i in edges:
  if i not in accepted and ds.join(i,par[i]):accepted.add(i)
 assert all(ds.label(i)>=0 for i in low)
 return accepted,{i:ds.label(i) for i in low}
def anc(i,j,par):
 while i>=0:
  if i==j:return True
  i=par[i]
 return False
def first(i,b,par):
 while i<b:i=par[i]
 return i

def mat(n,m,f=lambda i,j:0):return [[F(f(i,j)) for j in range(m)] for i in range(n)]
def tr(a):return list(map(list,zip(*a)))
def mm(a,b):return mat(len(a),len(b[0]),lambda i,j:sum(x*y for x,y in zip(a[i],(r[j] for r in b))))
def add(a,b):return mat(len(a),len(a[0]),lambda i,j:a[i][j]+b[i][j])
def sc(a,s):return mat(len(a),len(a[0]),lambda i,j:a[i][j]*s)
def sub(a,b):return add(a,sc(b,-1))
def diag(d):return mat(len(d),len(d),lambda i,j:d[i] if i==j else 0)
def block(a,i,j):return [[a[u][v] for v in j] for u in i]
def inv(a):
 n=len(a); b=[row[:]+e for row,e in zip(a,diag([1]*n))]
 for k in range(n):
  p=next(i for i in range(k,n) if b[i][k]);b[k],b[p]=b[p],b[k];d=b[k][k];b[k]=[x/d for x in b[k]]
  for i in range(n):
   if i!=k and b[i][k]:
    z=b[i][k];b[i]=[x-z*y for x,y in zip(b[i],b[k])]
 return [r[n:] for r in b]
def schur(a,w,h):return sub(block(a,w,w),mm(mm(block(a,w,h),inv(block(a,h,h))),block(a,h,w))) if h else block(a,w,w)
def psd(a):
 b=[r[:] for r in a];n=len(b)
 for i in range(n):
  d=b[i][i]
  if d<0:return False
  if d==0:
   if any(b[i][j] for j in range(i+1,n)):return False
   continue
  for j in range(i+1,n):
   for k in range(i+1,n):b[j][k]-=b[j][i]*b[i][k]/d
 return True
def lap(n,edges):
 a=mat(n,n)
 for u,v,w in edges:
  a[u][u]+=w
  if v>=0:a[v][v]+=w;a[u][v]-=w;a[v][u]-=w
 return a
rng=Random(6251643);counts={k:0 for k in ['low_cut_edges','offset_edges','projected_suffix_monotonicity','contract_subset_exact','right_shrink','literal_local_relative','exterior_diag','kernel','nontrivial_cross_low']}
for run in range(1250):
 n=rng.randrange(5,45);par=[rng.randrange(i+1,n) for i in range(n-1)]+[-1];me=sorted(rng.randrange(0,200) for i in range(n));we=sorted((rng.randrange(-200,200) for i in range(n-1)),reverse=True)+[-10000];weights=[F(2)**e for e in we];mass=[F(2)**e for e in me];s=[weights[i]/mass[i] for i in range(n-1)]+[F(0)]
 b=rng.randrange(1,n-1);a=rng.randrange(b,n);low=set(range(b,n));oldlow=set(range(a,n));centers={n-1}|{i for i in low if rng.randrange(3)==0};oldcenters={first(i,a,par) for i in centers}|{i for i in oldlow if rng.randrange(3)==0};acc,labels=quotient(par,weights,low,centers);old,_=quotient(par,weights,oldlow,oldcenters)
 assert old<=acc;counts['projected_suffix_monotonicity']+=1
 alt,lab2=quotient(par,weights,low,centers,sorted(old));assert alt==acc and lab2==labels;counts['contract_subset_exact']+=1
 rem={n-1}|{i for i in centers if rng.randrange(2)};new,_=quotient(par,weights,low,rem);assert acc<=new;counts['right_shrink']+=1
 cap=s[b]
 for e in low-acc-{n-1}:
  u,v=labels[e],labels[par[e]];assert weights[e]<=cap*mass[u] and weights[e]<=cap*mass[v];counts['offset_edges']+=1
  for j in low-{n-1}:
   if anc(u,j,par)!=anc(v,j,par):assert weights[e]<=weights[j];counts['low_cut_edges']+=1
# Two separated W branches and distinct free low root centers, extra small cross edges.
for run in range(60):
 n=7;par=[2,3,4,5,6,6,-1];high=[0,1];W=[2,3];low=[4,5,6];centers=set(low);ms=[1,2,4,8,16,32,64];mass=[F(i*i) for i in ms];k=12+run%4;root_s=[F(2)**k,F(2)**(k+1),F(2),F(1),F(2)**(-k),F(2)**(-k-1),F(0)];s=[x*x for x in root_s];weights=[s[i]*mass[i] for i in range(n)];t=F(rng.randrange(4,8),4)
 edges=[(i,par[i],weights[i]) for i in range(n-1)];edges += [(2,3,min(weights[4],weights[5])/8),(0,3,min(weights[2],weights[3],weights[4],weights[5])/16)]
 L=lap(n,edges);Lr=lap(n,edges[:n-1]);Fmat=mat(n,n,lambda i,j:F(ms[i],ms[j]) if anc(i,j,par) else 0);J=mm(tr(Fmat),Fmat);Mhi=diag([1/F(x) for x in ms]);H=mm(mm(Mhi,L),Mhi);U=mm(mm(tr(Fmat),H),Fmat);C=mat(n,n,lambda i,j:U[i][j]/(root_s[i]*root_s[j]) if root_s[i] and root_s[j] else i==j);SW=diag([root_s[i] for i in W]);J0=schur(J,W,low);U0=mm(mm(SW,schur(C,W,high)),SW);gprime=sub(J0,mm(mm(J0,inv(add(J0,sc(U0,1/t)))),J0))
 keep=W+low;Lloc=schur(L,keep,high);agg=[mass[0]+mass[2],mass[1]+mass[3],mass[4],mass[5],mass[6]];A=diag(agg);literal=sub(A,mm(mm(A,inv(add(A,sc(Lloc,1/t)))),A));X=mat(len(keep),n,lambda i,j:1/F(ms[j]) if anc(keep[i],j,par) else 0);full=mm(mm(tr(X),literal),X);inside=block(full,W,W)
 # Additive 1/100 on inner ordinary normalized coordinates; actual relative also in these fixtures.
 assert psd(sub(inside,sc(gprime,F(99,100)))) and psd(sub(sc(gprime,F(101,100)),inside));counts['literal_local_relative']+=1
 assert all(full[6][j]==0 for j in range(n));counts['kernel']+=1
 for j in range(n-1):assert full[j][j]<=n and full[j][j]<=n*n*s[j]/t;counts['exterior_diag']+=1
 assert Lloc[0][1]<0;counts['nontrivial_cross_low']+=1
print(json.dumps(counts,sort_keys=True,indent=2))
