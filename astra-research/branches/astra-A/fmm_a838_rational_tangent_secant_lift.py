"""Marked tangent triples and exact two-product odd-characteristic lift."""
import argparse,collections,functools,itertools,json,math,time
from pathlib import Path
from fractions import Fraction
import numpy as np
import flint
p=argparse.ArgumentParser();p.add_argument('--seconds',type=int,default=55);p.add_argument('--limit',type=int,default=60);a=p.parse_args()
N='FMM-A675-native-signed-aligned-full-313-exact.json'
F=json.load(open('FMM-A773-recent-verified-seed-pair-span-rank.json'))
D=[49,63,63]
truth={(7*i+k,9*k+j,7*j+i):1 for i,k,j in itertools.product(range(7),range(7),range(9))}
def expand(T):
 A=collections.Counter()
 for V in T:
  X=[[(i,x)for i,x in enumerate(v)if x]for v in V]
  for (i,u),(j,v),(k,w) in itertools.product(*X):A[i,j,k]+=u*v*w
 return {k:x for k,x in A.items()if x}
def normal(V):
 g=math.gcd(*V)
 if next(v for v in V if v)<0:g=-g
 return (tuple(v//g for v in V),g)
def load(f):
 O=json.load(open(f))
 if not all(k in O for k in 'uvw'):return
 T=list(zip(*(list(map(tuple,O[k]))for k in 'uvw')))
 if len(T)!=313 or not all(type(x) is int for t in T for v in t for x in v):return
 if expand(T)!=truth:return
 return T
def times(A,s):return tuple(x*s for x in A)
def plus(A,B,s=1):return tuple(x+s*y for x,y in zip(A,B))
def coeff_solve(T,H,X,k):
 u,v=[i for i in range(3)if i!=k]
 R=[i for i in range(313)if i not in H]
 A0=[np.multiply.outer(T[i][u],T[i][v]).reshape(-1).astype(np.int64)for i in R]
 V=np.multiply.outer(X[u],X[v]).reshape(-1).astype(np.int64)
 B={}
 for A in A0:
  y=A%101
  while np.any(y):
   i=int(np.flatnonzero(y)[0])
   if i not in B:B[i]=(y*pow(int(y[i]),-1,101))%101;break
   y=(y-y[i]*B[i])%101
 if len(B)!=len(R):return 'not_independent',None
 y=V%101
 for i in sorted(B):
  if y[i]:y=(y-y[i]*B[i])%101
 if np.any(y):return 'excluded',None
 Q=list(B)
 M=flint.fmpq_mat([[int(x[i])for x in A0]for i in Q])
 Y=M.solve(flint.fmpq_mat([[int(V[i])]for i in Q]))
 C=[Fraction(str(Y[i,0]))for i in range(len(R))]
 # Row reconstruction exact (rare branch).
 E=collections.Counter()
 for q,X in zip(C,A0):
  if q:
   for j in np.flatnonzero(X):E[int(j)]+=q*int(X[j])
 if {j:v for j,v in E.items()if v}!={int(j):int(V[j])for j in np.flatnonzero(V)}:
  return 'excluded_exact',None
 return 'positive',dict(zip(R,C))
dirs=list(dict.fromkeys([N,*[x['path']for x in F['seeds']]]));out=[];t0=time.monotonic();found=None
for f in dirs[:a.limit]:
 if time.monotonic()-t0>a.seconds:break
 T=load(f)
 if T is None:continue
 G=[list(map(normal,x))for x in T];L=list(zip(*[[t[k][0]for t in G]for k in range(3)]))
 ix=[collections.defaultdict(list)for _ in range(3)]
 for i,t in enumerate(L):
  for k in range(3):ix[k][t[k]].append(i)
 tri=[]
 for i,(u,v,w) in enumerate(L):
  for j in ix[2][w]:
   if i==j:continue
   a0,b0,_=L[j]
   if a0==u or b0==v:continue
   for k in ix[1][v]:
    if k==i or k==j:continue
    a1,_,c1=L[k]
    if a1!=a0 or c1==w:continue
    tri.append((i,j,k))
 stats=collections.Counter()
 for i,j,k in tri:
  if time.monotonic()-t0>a.seconds:break
  A=L[j][0];B0=L[i][1];C=L[i][2]
  X0=[times(L[h][ax],math.prod(v for w,v in G[h]))for ax,h in enumerate([i,j,k])]
  # The tangent terms + product of the three increments equal a two-product secant.
  for q in range(3):
   st,V=coeff_solve(T,{i,j,k},X0,q);stats[st]+=1
   if V is None:continue
   W=[]
   for h,t in enumerate(T):
    if h in {i,j,k}:continue
    t=list(t);s=V[h]
    # Subtract the extra cubic term through the fixed paired span.
    if s:t[q]=plus(t[q],X0[q],-s)
    W.append(tuple(t))
   W.append((plus(A,X0[0]),plus(B0,X0[1]),times(plus(C,X0[2]),Fraction(1,2))))
   W.append((plus(A,X0[0],-1),plus(B0,X0[1],-1),times(plus(C,X0[2],-1),Fraction(-1,2))))
   assert len(W)==312 and expand(W)==truth
   found='FMM-A838-779-exact-Q-312-tangent-secant.json'
   with open(found,'x')as file:
    okw=dict(n=[7,7,9],m=312,**{s:[[str(x)for x in v]for v in V]for s,V in zip('uvw',zip(*W))})
    json.dump(okw,file,separators=(',',':'));file.write('\n')
   print('VERIFIED',found,f,(i,j,k),q,flush=True)
   break
  if found:break
 print(f,'tangent triples',len(tri),'paired absorption',dict(stats),flush=True)
 out.append(dict(seed=f,triples=tri,tests=stats))
 if found:break
with open('FMM-A838-rational-tangent-secant-lift.json','x')as f:
 json.dump(dict(results=out,full_rank312=found),f,indent=2);f.write('\n')
print('verified integer seeds',len(out),'total tangent triples',sum(len(v['triples'])for v in out),'witness',found,flush=True)
