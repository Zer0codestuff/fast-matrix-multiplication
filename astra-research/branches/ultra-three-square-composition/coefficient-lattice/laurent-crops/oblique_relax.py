#!/usr/bin/env python3
"""Exact incidence relaxation for arbitrary physical codimension-one Laurent crops."""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict,Counter
import json
from literal import load,kprod,ONE

def basis(Z):
 G={}
 for row in Z:
  a=list(map(F,row))
  for i,b in sorted(G.items()):
   if a[i]:a=[x-a[i]*y for x,y in zip(a,b)]
  if any(a):i=next(i for i,v in enumerate(a)if v);G[i]=[x/a[i]for x in a]
 for i in sorted(G,reverse=True):
  for j in G:
   if j<i and G[j][i]:G[j]=[x-G[j][i]*y for x,y in zip(G[j],G[i])]
 return tuple(tuple(G[j])for j in sorted(G))

def inside(v,S):
 x=list(v)
 for row in S:
  j=next(j for j,z in enumerate(row)if z)
  if x[j]:x=[u-x[j]*z for u,z in zip(x,row)]
 return not any(x)

def meet(A,B):
 G={}
 for i,row in enumerate(A+B):
  a=list(row);c=[F(int(i==j))for j in range(len(A+B))]
  for k,(b,d)in sorted(G.items()):
   if a[k]:r=a[k];a=[u-r*v for u,v in zip(a,b)];c=[u-r*v for u,v in zip(c,d)]
  if any(a):k=next(k for k,u in enumerate(a)if u);r=a[k];G[k]=([x/r for x in a],[x/r for x in c])
  else:
   q=tuple(sum(c[k]*A[k][j]for k in range(len(A)))for j in range(len(row)));assert any(q)
   return basis((q,))
 return ()

def main():
 n,A=load(ONE/'packet-compiler'/'laurent-verified-smirnov333-20-182-approx.json');n,T=kprod(A,A,n,n)
 S=[set()for _ in range(3)];C=[[]for _ in range(3)]
 for G in T:
  for m,V in enumerate(G):
   f=(m+1)%3;Q=defaultdict(dict)
   for s,e,c in V:Q[e][s]=c
   Mat=list(Q.values());emin=min(Q)
   for t in (1,2,-1):
    z=defaultdict(int)
    for i,e,c in V:z[i]+=c*t**(e-emin)
    Mat.append(z)
   Z=set();bad=False
   for D in Mat:
    M=tuple(tuple(D.get(i*n+j,0)for j in range(n))for i in range(n));R=basis(M);r=len(R)
    if r>=3:bad=True;break
    if r:Z.add((r,basis(tuple(zip(*M))),R))
   if bad:C[m].append(None)
   else:
    C[m].append(Z)
    for _,a,b in Z:S[m].add(a);S[f].add(b)
 print('support labels',*[len(U)for U in S],flush=True)
 sig=[];cache={}
 for m,U in enumerate(S):
  P=sorted(x for x in U if len(x)==2);Q=set(x for x in U if len(x)==1)
  for a,b in combinations(P,2):
   z=meet(a,b)
   if z:Q.add(z)
  ids={v:j for j,v in enumerate(sorted(U))};X=[(0,None)]
  for q in sorted(Q):X.append((sum(1<<j for u,j in ids.items()if inside(q[0],u)),q))
  X.extend((1<<ids[p],p)for p in P)
  sig.append(list(dict(X).items()));cache[m]=ids
 print('signature sizes',*[len(U)for U in sig],flush=True)
 D=[]
 for m in range(3):
  f=(m+1)%3;D.append([[0]*len(sig[f])for _ in sig[m]])
  masks=([],[])
  for side,z in enumerate((m,f)):
   for j in range(len(cache[z])):masks[side].append(sum(1<<i for i,(a,_)in enumerate(sig[z])if a>>j&1))
  for k,Q in enumerate(C[m]):
   if Q is None:continue
   aa,bb=(1<<len(sig[m]))-1,(1<<len(sig[f]))-1;cases=[]
   for r,a,b in Q:
    i,j=cache[m][a],cache[f][b]
    if r==2:aa&=masks[0][i];bb&=masks[1][j]
    else:cases.append((i,masks[1][j]))
   while aa and bb:
    v=aa&-aa;aa^=v;i=v.bit_length()-1;x=bb;A=sig[m][i][0]
    for bit,U in cases:
     if not A>>bit&1:x&=U
    while x:
     v=x&-x;x^=v;D[m][i][v.bit_length()-1]|=1<<k
 best=0;cnt=0
 for i,j,k in product(*map(lambda X:range(len(X)),sig)):
  v=(D[0][i][j]|D[1][j][k]|D[2][k][i]).bit_count()
  if v>best:best=v;cnt=0
  if v==best:cnt+=1
 print(json.dumps({'charted_signatures':[len(U)for U in sig],'largest_relaxed_deleted':best,'maximal_relaxed_charts':cnt,'surviving_lower':len(T)-best},sort_keys=True),flush=True)
if __name__=='__main__':main()
