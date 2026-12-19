#!/usr/bin/env python3
"""Three-slice 5n/4 endpoint, with exact supplied determinant factors."""
from three import *
from boundary import det,adj,interp,rem,ev,gcd,polytrim,scale
import random

def augment(v,d):
 V=v.copy()
 for e in I(d):
  if rank(V+[e])>len(V):V.append(e)
 assert len(V)==d
 return V

def fixture(n,k,seed):
 rng=random.Random(seed);d=n+k;H=I(d)
 for _ in range(13*d):
  i,j=rng.sample(range(d),2);c=rng.choice((-1,1))
  H[i]=[x+c*y for x,y in zip(H[i],H[j])]
 invH=inv(H); eig=[list(range(d)),rng.sample(range(-4*d,4*d),d)]
 E,F=[mm(mm(H,diag(e)),invH)for e in eig]
 return E,F,eig

def data(E,F):
 n=4*len(E)//5;k=len(E)-n;d=2*k
 A=[r[:n]for r in E[:n]];B=[r[:n]for r in F[:n]]
 La=[r[n:]for r in E[:n]];Lb=[r[n:]for r in F[:n]]
 Ra=[r[:n]for r in E[n:]];Rb=[r[:n]for r in F[n:]]
 f0,G=models(A,B);k0,W,V,T,S=f0
 assert k0==k and len(T)==len(S)==2*k
 L=left(W);R=tr(left(tr(V)))
 Hl=tr(mm(left(tr(T)),mm(L,La)+mm(L,Lb)))
 Hr=mm(hcat(neg(mm(Rb,R)),mm(Ra,R)),tr(left(tr(S))))
 C1=tr(augment(Hl,d));C2=augment(Hr,d);assert inv(C1) and inv(C2)
 Z=[mm(mm(C2,g),C1)for g in G]
 X=[];Y=[]
 for g in Z:
  assert not nz([r[:k]for r in g[:k]])
  X.append([r[k:]for r in g[:k]]);Y.append([r[:k]for r in g[k:]])
 scalar=det(C2)*det(C1)
 for t,u in itertools.product(range(d+1),repeat=2):
  assert det(add(G[0],add(scale(G[1],t),scale(G[2],u))))*scalar==((-1)**k)*det(add(X[0],add(scale(X[1],t),scale(X[2],u))))*det(add(Y[0],add(scale(Y[1],t),scale(Y[2],u))))
 return A,B,f0,G,X,Y

def reconstruct(A,B,f0,G,F1,F2):
 k,W,V,T,S=f0;d=len(T)
 if any(len(polytrim(f))!=k+1 for f in (F1,F2)) or len(gcd(F1,F2))!=1:return None
 if any(len(gcd(f,[i*v for i,v in enumerate(f)if i]))!=1 for f in (F1,F2)):return None
 valu=[adj(add(G[0],scale(G[1],t)))for t in range(d)]
 poly=[[interp([a[i][j]for a in valu])for j in range(d)]for i in range(d)]
 out=[]
 for f in (F1,F2):
  X=[]
  for j in range(d):
   p=[rem(poly[i][j],f)for i in range(d)]
   X.extend([v[t]if t<len(v)else 0 for v in p]for t in range(k))
  assert rank(X)==k
  # The span of these coefficient columns is the span at the distinct roots.
  Z=mm(rows(X),T);out.append(complete(A,B,W,V,Z))
 return out

def verify(A,B,eig,z,n,k):
 r=n+k;Z=z["extension"];rest=[I(n),A,B];P0=[]
 for h,v in enumerate(eig[0]):
  P=I(r)
  for j,w in enumerate(eig[0]):
   if j!=h:P=scale(mm(P,sub(Z[0],diag([w]*r))),Q(1,v-w))
  assert rank(P)==1 and mm(P,P)==P
  for j in range(2):assert mm(Z[j],P)==scale(P,eig[j][h])
  P0.append([s[:n]for s in P[:n]]);assert rank(P0[-1])==1
 for i,j,p in itertools.product(range(3),range(n),range(n)):
  assert sum(M[j][p]*(1 if i==0 else eig[i-1][h])for h,M in enumerate(P0))==rest[i][j][p]
 return 3*n*n
def main():
 res=[]
 for k in (2,3,4):
  n=4*k;E,F,eig=fixture(n,k,6389);A,B,f0,G,X,Y=data(E,F)
  f,g=[interp([det(add(Z[0],scale(Z[1],t)))for t in range(k+1)])for Z in(X,Y)]
  z=reconstruct(A,B,f0,G,f,g);assert z is not None
  assert z[1]["status"]=="commuting extension"
  count=verify(A,B,eig,z[1],n,k)
  assert z[0]["status"]!="commuting extension"
  res.append({"n":n,"k":k,"rank":n+k,"seed":6389,"wrong_assignment":z[0]["status"],"right_assignment":z[1]["status"],"verified_tensor_coefficients":count,"pencil_factor_degrees":[len(f)-1,len(g)-1]})
 print(json.dumps(res,default=str,indent=2))
if __name__=="__main__":main()
