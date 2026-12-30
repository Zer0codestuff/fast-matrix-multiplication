#!/usr/bin/env python3
from itertools import product
from fractions import Fraction as Q
import json

def submod(f,n):
 return all(f[s|1<<i]+f[s|1<<j]>=f[s]+f[s|1<<i|1<<j] for s in range(1<<n) for i in range(n) for j in range(i+1,n) if not (s>>i&1 or s>>j&1))
def F(f,A,n,s,t):
 ans=Q(0)
 for mask in range(1<<n):
  p=Q(1)
  for v in range(n):
   x=s if A>>v&1 else t
   p*= x if mask>>v&1 else 1-x
  ans+=p*f[mask]
 return ans

def thresholds(labels,A,n,i,j):
 return sum(1<<v for v in range(n) if labels[v]<(i if A>>v&1 else j))
def block_checks(f,A,n,k):
 values=[[0]*3 for _ in range(k)]
 controls=0
 for labels in product(range(k),repeat=n):
  pre=0; pos=neg=0
  for i in range(1,k+1):
   old=pre;u=w=0
   for v in range(n):
    if labels[v]==i-1:
     d=f[pre|1<<v]-f[pre];pre|=1<<v
     u+=max(d,0);w+=max(-d,0)
   mixed=thresholds(labels,A,n,i-1,i)
   assert pre==thresholds(labels,A,n,i,i)
   assert old==thresholds(labels,A,n,i-1,i-1)
   assert u>=f[pre]-f[mixed] and w>=f[old]-f[mixed]
   assert u-w==f[pre]-f[old]
   pos+=u;neg+=w;controls+=5
   values[i-1][0]+=f[pre];values[i-1][1]+=f[mixed];values[i-1][2]+=f[old]
  T=0;R=0
  for v in sorted(range(n),key=lambda v:(labels[v],v)):
   if f[R|1<<v]>f[R]:T|=1<<v
   R|=1<<v
  assert f[T]>=f[0]+pos and pos-neg==f[-1]-f[0];controls+=2
 for j,(p,m,old) in enumerate(values,1):
  assert Q(p,k**n)==F(f,A,n,Q(j,k),Q(j,k))
  assert Q(m,k**n)==F(f,A,n,Q(j-1,k),Q(j,k))
  assert Q(old,k**n)==F(f,A,n,Q(j-1,k),Q(j-1,k));controls+=3
 return controls

def mixture_checks(f,A,n):
 # A rational finite control satisfying (1) with eta=1/8 by concavity.
 # No claim of small support: the actual public theorem is used abstractly.
 k=4; den=8*(1<<n); w=[7]*(1<<n);w[0]+=1<<(n-1);w[-1]+=1<<(n-1)
 tab=[[0]*(k+1) for _ in range(k+1)]
 for X,Y in product(range(1<<n),repeat=2):
  labels=[2*(X>>v&1)+(Y>>v&1) for v in range(n)]
  for i,j in product(range(k+1),repeat=2):
   tab[i][j]+=w[X]*w[Y]*f[thresholds(labels,A,n,i,j)]
 for i,j in product(range(k+1),repeat=2):
  got=Q(tab[i][j],den*den); exp=F(f,A,n,Q(i,k),Q(j,k))
  assert Q(7,8)**2*exp<=got<=exp
 return 25

def ledger(f,A,n,k):
 M=max(f)
 if not M:return 0
 f=[Q(x,M) for x in f];a,b=f[0],f[-1];C,D=1-a,1-b;h=Q(1,k)
 p=[F(f,A,n,Q(j,k),Q(j,k)) for j in range(k+1)]
 z=[y-((1-Q(j,k))*a+Q(j,k)*b) for j,y in enumerate(p)]
 assert min(z)>=0 and z[0]==z[-1]==0; total=Q(0);count=3
 for i in range(1,k+1):
  m=F(f,A,n,Q(i-1,k),Q(i,k));add=p[i]-m;dele=p[i-1]-m;drift=p[i]-p[i-1]
  assert add-dele==drift;count+=1
  if i<k:assert add>=h*(C-z[i]/(1-Q(i,k)));count+=1
  if i>1:assert dele>=h*(D-z[i-1]/Q(i-1,k));count+=1
  total+=max(0,add,drift,dele+drift)
  if Q(i-1,k)>=Q(1,8) and Q(i,k)<=Q(7,8):assert abs(z[i]-z[i-1])<=9*h;count+=1
 assert a+total >= Q(414,1000)+Q(29,100)*(a+b)-140*h
 return count+1

n=3;tables=0;controls=0;mix=0;large=0;examples=[]
for f in product(range(3),repeat=1<<n):
 if not submod(f,n):continue
 tables+=1;A=max(range(1<<n),key=f.__getitem__)
 controls+=block_checks(f,A,n,4)
 mix+=mixture_checks(f,A,n)
 if len(examples)<32 and f[A]>0 and f[0]!=f[-1]:examples.append((f,A))
# Directed cuts, coverage-minus-contained-set, and general exact tables.
for weights in [((0,1,2),(1,0,3),(4,1,0)),((0,5,0),(0,0,7),(0,0,0)),((0,2,2),(2,0,2),(2,2,0))]:
 f=tuple(sum(weights[v][w] for v in range(n) for w in range(n) if mask>>v&1 and not mask>>w&1) for mask in range(1<<n));examples.append((f,max(range(1<<n),key=f.__getitem__)))
for f,A in examples:large+=ledger(f,A,n,1024)
assert Q(1414,1000)**2<2 and 2*Q(71,100)**2>1 and Q(3,4)**2>Q(1,2)
print(json.dumps(dict(submodular_tables=tables,block_controls=controls,hybrid_exact_controls=mix,large_grid_examples=len(examples),discrete_ledger_controls=large,exact_constant_guards=3,total_controls=controls+mix+large+3),sort_keys=True,indent=2))
