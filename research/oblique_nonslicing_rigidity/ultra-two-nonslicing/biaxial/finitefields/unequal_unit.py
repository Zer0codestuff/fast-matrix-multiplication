"""Arbitrary-width unit-row product covers/packs with integer triangular decoders."""
from collections import Counter
from itertools import product
import random,json

def realize(m,p,widths,cover):
 assert m>=1 and p>=1 and all(1<=x<=p for x in widths)
 total=sum(widths);assert total>=m*p if cover else total<=m*p
 starts=[];n=0
 for x in widths:
  z=min(x,m*p-n)
  if z==0:break
  starts.append((n,n+z));n+=z
 N=max(m,len(starts));orig=[Counter()for _ in range(N)];left=[0]*N;right=[0]*N
 for j,(A,B) in enumerate(starts):
  for k in range(A,B):i=k//p;orig[i][j]+=1;left[i]+=1;right[j]+=1
 G=[Counter(d)for d in orig];v=0
 for i in range(N):
  x=p-left[i]
  while x:
   while right[v]>=p:v+=1
   z=min(x,p-right[v]);G[i][v]+=z;right[v]+=z;x-=z
 assert set(right)=={p}
 labels=[{}for _ in starts];supports=[set()for _ in starts]
 for c in range(p):
  M=[-1]*N
  def augment(i,seen):
   for v,n in G[i].items():
    if n and v not in seen:
     seen.add(v)
     if M[v]<0 or augment(M[v],seen):M[v]=i;return True
   return False
  for i in range(N):assert augment(i,set())
  for j,i in enumerate(M):
   G[i][j]-=1
   if orig[i][j]:orig[i][j]-=1;labels[j][c]=i;supports[j].add(i)
 assert all(not any(g.values())for g in orig)
 assert sum(map(len,labels))==n
 cuts=set();off=0
 for t in supports:
  assert 1<=len(t)<=2
  if len(t)==2:
   i,j=sorted(t);assert j==i+1 and i not in cuts;cuts.add(i)
 for c in range(p):
  E={(w[c],i)for w,t in zip(labels,supports)if c in w for i in t if i!=w[c]}
  A=[w[c]for w in labels if c in w];assert len(A)==len(set(A))
  assert all(abs(i-j)==1 and (j,i) not in E for i,j in E)
  if cover:assert len(A)==m
  off+=len(E)
 return dict(calls_total=len(widths),effective_calls=len(starts),rank=n,off_diagonal_edges=off)

if __name__=='__main__':
 T=R=E=0
 for m,p,c in product(range(1,13),repeat=3):
  if c>p:continue
  for mode in (False,True):
   L=(m*p+(c-1 if mode else 0))//c;z=realize(m,p,[c]*L,mode);T+=1;R+=z['rank'];E+=z['off_diagonal_edges']
 gen=random.Random(30147)
 for i in range(2200):
  m,p=gen.randint(1,20),gen.randint(1,20);L=[];left=m*p
  while left>0:
   q=gen.randint(1,p);L.append(q);left-=q
  C=realize(m,p,L,True);P=realize(m,p,L[:-1]if left<0 else L,False);T+=2;R+=C['rank']+P['rank'];E+=C['off_diagonal_edges']+P['off_diagonal_edges']
 print(json.dumps(dict(rectangular_cases=T,rank_entries=R,off_diagonal_edges=E,violations=0,mode='acyclic integer decoder for arbitrary unequal 1-by-c_i leaves'),indent=2))
