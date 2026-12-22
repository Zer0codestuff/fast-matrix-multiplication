#!/usr/bin/env python3
"""Find five rank-one coset points for the 4x3x3 cut companion in char 2."""
import itertools,json
for h,irr in [(2,7),(3,11),(4,19),(5,37)]:
 q=2**h;xs=range(q);nn=range(1,q)
 def mul(x,y):
  z=0
  while y:
   if y&1:z^=x
   y>>=1;x<<=1
   if x&q:x^=irr
  return z
 M=[[mul(x,y)for y in xs]for x in xs]
 Iv=[0]+[next(y for y in nn if M[x][y]==1)for x in nn]
 def key(v):
  a,b,c,d,e,f,g,h,i=v
  return a^e^i,c^d,b^g,f,h
 def add(A,B):return [a^b for a,b in zip(A,B)]
 def rank(A):
  P=[]
  for a in A:
   a=a.copy()
   for v,p in P:
    x=a[p]
    if x:a=add(a,M[x]) if False else [u^M[x][z]for u,z in zip(a,v)]
   if any(a):
    p=next(i for i,x in enumerate(a)if x);P.append(([M[Iv[a[p]]][x]for x in a],p))
  return len(P)
 def emit(G,g):
  if len(G)<5:return False
  for s in itertools.combinations(G,5):
   A=[[M[a][b]for a,b in itertools.product(x,y)]for x,y in s]
   assert all(key(a)==g for a in A)
   if rank([add(A[0],x)for x in A[1:]])==4:
    print(json.dumps({'q':q,'irreducible_binary':irr,'coset':g,'factors':s,'dyads':A},indent=2))
    return True
  return False
 ans=False
 for e,f in itertools.product(nn,repeat=2):
  G={}
  for rho,u,x in itertools.product(nn,xs,xs):
   y=M[f][Iv[rho]];v=(u,1,rho);w=(x,y,e)
   A=[M[a][b]for a,b in itertools.product(v,w)];g=key(A)
   L=G.setdefault(g,[]);L.append((v,w))
   if len(L)==5 and emit(L,g):
    ans=True;break
  if ans:break
  for g,L in G.items():
   if len(L)>5 and emit(L,g):ans=True;break
  if ans:break
 if ans:break
else: print('none')
