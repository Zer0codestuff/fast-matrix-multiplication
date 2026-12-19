#!/usr/bin/env python3
"""Find reproducible characteristic-zero exterior minors on a signed support."""
from finish import *
import random
def compress(X):
 J=[i for i,z in basis([tuple(v%P for v in x)for x in X])]
 return [[x[i]%P for i in J] for x in X],J
def prank(mat):
 return len(basis([tuple(x)for x in mat]))
def ext(X,B,V,p):
 n=len(X[0]);b=len(B[0]);v=len(V[0]);r=len(B)
 src=[sum(1<<i for i in S)for S in C(range(n),p)];out={sum(1<<i for i in S):j for j,S in enumerate(C(range(n),p+1))};cap=math.comb(n-1,p)
 if min(len(src)*b,len(out)*v)<=(r-1)*cap:return 0,cap
 cols=[]
 for s in src:
  c0=[[0]*(len(out)*v)for _ in range(b)]
  for x,y,z in zip(X,B,V):
   for j,w in enumerate(x):
    if not w or s>>j&1:continue
    k=v*out[s|1<<j];w*=(-1)**((s&((1<<j)-1)).bit_count())
    for i,yy in enumerate(y):
     if yy:
      h=w*yy%P
      for j0,zz in enumerate(z):c0[i][k+j0]+=h*zz
  cols.extend([tuple(w%P for w in c)for c in c0])
 return prank(cols),cap
def signed(T,I):
 rng=random.Random(631337);Fs,J=zip(*(compress([m[i]for i in I])for m in T))
 for a in range(3):
  A=Fs[a];B=Fs[(a+1)%3];W=Fs[(a+2)%3];n=len(A[0])
  for k in range(min(7,n),1,-1):
   if k==n:Ps=[None]
   else:Ps=[[[int(j==t)for j in range(n)]for t in use]for use in C(range(n),k)]+[[[rng.randrange(-5,6)for _ in range(n)]for _ in range(k)]for rep in range(6)]
   for H in Ps:
    X=A if H is None else [[sum(x*y for x,y in zip(row,h))%P for h in H] for row in A]
    for p in range(k):
     rk,cap=ext(X,B,W,p)
     if rk>(len(I)-1)*cap:return {"axis":a,"mode_coordinates":J,"projection":H,"p":p,"prime":P,"rank":rk,"atom_cap":cap}
 return None
def main():
 raw=src.read_bytes();assert hashlib.sha256(raw).hexdigest()==SHA
 d=json.loads(raw);T=[d[k]for k in "uvw"];cs=json.loads((D/"seven-signed.json").read_text())["unresolved"]
 ok={};fail=[]
 for I in cs:
  z=signed(T,I)
  if z:ok[str(I)]=z
  else:fail.append(I)
 print(json.dumps({"signed_minors":ok,"unresolved":fail},indent=2))
if __name__=="__main__":main()
