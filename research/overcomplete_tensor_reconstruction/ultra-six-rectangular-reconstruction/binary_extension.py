#!/usr/bin/env python3
"""Exact three-slice recovery over fixed binary extension fields."""
from pathlib import Path
import random,itertools,json

def build(bits,irr):
 p=1<<bits
 mul0=[[0]*p for _ in range(p)]
 for x in range(p):
  for y in range(p):
   a=x;b=y;z=0
   while b:
    if b&1:z^=a
    a<<=1
    if a&p:a^=irr
    b>>=1
   mul0[x][y]=z
 inv=[0]+[row.index(1)for row in mul0[1:]]
 def ax(t):
  z=0
  for x in t:z^=x
  return z
 def dot(a,b):return ax(mul0[x][y]for x,y in zip(a,b))
 def tr(A):return [list(r)for r in zip(*A)]
 def mm(A,B):return [[dot(a,b)for b in zip(*B)]for a in A]
 def canon(a):
  t=inv[next(x for x in a if x)];return tuple(mul0[t][x]for x in a)
 def elim(A,lim=None):
  T=[list(r)for r in A];n=len(T[0])if lim is None else lim;ids=[];j=0
  for i in range(n):
   a=next((k for k in range(j,len(T))if T[k][i]),None)
   if a is None:continue
   T[a],T[j]=T[j],T[a];T[j]=[mul0[inv[T[j][i]]][x]for x in T[j]]
   for k in range(len(T)):
    if k==j:continue
    h=T[k][i]
    if h:T[k]=[x^mul0[h][y]for x,y in zip(T[k],T[j])]
   ids.append(i);j+=1
  return T[:j],ids
 def ker(A):
  T,J=elim(A);n=len(A[0])
  return [[int(j==t)if j not in J else T[J.index(j)][t]for j in range(n)]for t in range(n)if t not in J]
 def rank(A):return len(elim(A)[1])
 def dirs():
  for a,b in itertools.product(range(p),repeat=2):yield (1,a,b)
  for a in range(p):yield (0,1,a)
  yield (0,0,1)
 def run(m,n,r,seed):
  l=r-m
  for S in range(seed,seed+100):
   rng=random.Random(S);a=[]
   for i in range(l):
    while True:
     G=[[rng.randrange(p)for j in range(3)]for i in range(3)]
     if rank(G)==3:break
    for t in range(5):a.append(canon([dot(row,[1,t,mul0[t][t]])for row in G]))
   while len(a)<r:
    z=rng.randrange(1,p**3);a.append(canon([z%p,z//p%p,z//p**2]))
   if len(set(a))!=r:continue
   rest=[j for j in range(r)if j not in range(0,5*l,5)]
   b=[[int(j==s)for s in rest]for j in range(r)]
   for s,j in enumerate(range(0,5*l,5)):
    b[j]=[ax(b[t][h]for t in range(j+1,j+5))^b[5*l][h]^mul0[s+1][b[5*l+1][h]]for h in range(m)]
   v=list(range(r));rng.shuffle(v)
   if any(rank([a[j]for j in v[i:i+3]])!=3 for i in range(0,3*(r//3),3)):continue
   c=[[0]*n for _ in range(r)];col=0
   for i in range(0,3*(r//3),3):
    i0,i1,i2=v[i:i+3];c[i0][col]=c[i1][col+1]=c[i2][col]=c[i2][col+1]=1;col+=2
   for i in v[3*(r//3):]:c[i][col]=1;col+=1
   T=[[[ax(mul0[mul0[x[h]][y[i]]][z[j]]for x,y,z in zip(a,b,c))for j in range(n)]for i in range(m)]for h in range(3)]
   X,Y,Z=T;Z0=[[0]*n for _ in range(m)]
   M=[u+v+w for U,V,W in ((Z0,Z,Y),(Z,Z0,X),(Y,X,Z0))for u,v,w in zip(U,V,W)]
   L=ker(tr(M));assert len(L)==3*m-2*r
   good={}
   for t in dirs():
    h=next(j for j,x in enumerate(t)if x)
    Q0=[[v[j*m+i]^mul0[t[j]][v[h*m+i]]for i in range(m)]for v in L for j in range(3)if j!=h]
    U=ker(Q0)
    if U:good[t]=U
   if len(good)!=r or any(len(Q0)!=1 for Q0 in good.values()):continue
   actual=dict((x,canon(y))for x,y in zip(a,b));assert {x:canon(y[0])for x,y in good.items()}==actual
   a=list(good);b=[good[x][0]for x in a]
   D=tr([[mul0[v][w]for v in x for w in y]for x,y in zip(a,b)])
   U,J=elim([x+y for x,y in zip(D,[row for F in T for row in F])],r);assert J==list(range(r));c=[x[r:]for x in U]
   for h,i,j in itertools.product(range(3),range(m),range(n)):
    assert ax(mul0[mul0[x[h]][y[i]]][z[j]]for x,y,z in zip(a,b,c))==T[h][i][j]
   return {"field_order":p,"polynomial_bits":irr,"shape":[3,m,n],"r":r,"matched_coefficients":3*m*n,"directions_checked":p*p+p+1,"seed":S}
  raise RuntimeError("no transverse binary extension fixture")
 return run

def main():
 print(json.dumps([build(4,19)(13,10,15,990),build(5,37)(18,14,21,990)],indent=2))
if __name__=="__main__":main()
