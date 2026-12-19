#!/usr/bin/env python3
from low_rank_span import *
import low_rank_span as ls
def trim(p):
 p=list(p)
 while p and not p[-1]:p.pop()
 return p
def divpoly(p,q):
 p=trim(p);q=trim(q);r=[0]*max(0,(len(p)-len(q)+1))
 while p and len(p)>=len(q):
  h=Fraction(p[-1],q[-1]);j=len(p)-len(q);r[j]=h
  for i,t in enumerate(q):p[i+j]-=h*t
  p=trim(p)
 return trim(r),p
def gcd(p,q):
 while q:p,q=q,divpoly(p,q)[1]
 if p:p=[x/p[-1]for x in p]
 return p
def det(M):
 if len(M)==2:return M[0][0]*M[1][1]-M[0][1]*M[1][0]
 return sum((1 if j%2==0 else -1)*M[0][j]*det([[r[k]for k in range(3)if k!=j]for r in M[1:]])for j in range(3))
def classify(M,N,h,forms):
 b=len(M);c=len(M[0]);f=None
 for I in C(range(b),h+1):
  for J in C(range(c),h+1):
   vals=[det([[M[i][j]+t*N[i][j] for j in J]for i in I])for t in range(h+2)]
   a=vals[0];b0=vals[1]-a;c0=Fraction(vals[2]-2*vals[1]+a,2);z=Fraction(vals[3]-3*vals[2]+3*vals[1]-a,6)if h==2 else 0
   p=trim([a,b0-c0+2*z,c0-3*z,z])
   if not p:continue
   f=gcd(p if f is None else f,p)
   if len(f)==1:break
  if f is not None and len(f)==1:break
 if f is None:return "all",[]
 # Remove all affine roots where one specified support coordinate vanishes.
 for a,b0 in forms:
  if not b0:continue
  q=[a,b0]
  while len(f)>1:
   d,r=divpoly(f,q)
   if r:break
   f=d
 roots=[]
 if rr(N)<=h and all(b for a,b in forms):roots.append(None)
 if len(f)<=1:return "finite",roots
 # Extract small rational roots; anything left is conservatively retained.
 from itertools import product
 test=set(Fraction(a,b) for a,b in product(range(-16,17),range(1,17)))
 if len(f)==2:test.add(-f[0]/f[1])
 for z in test:
  if len(f)<=1:break
  if sum(v*z**i for i,v in enumerate(f)):continue
  roots.append(z)
  while len(f)>1:
   q,r=divpoly(f,[-z,1])
   if r:break
   f=q
 if len(f)==2:
  roots.append(-f[0]/f[1]);f=[1]
 return ("finite" if len(f)<=1 else "unknown"),roots
def refined(T,I,a):
 A,B,W=[compress([T[k][i]for i in I])[1]for k in [(a+t)%3 for t in range(3)]]
 A,B,W=[[[T[(a+t)%3][i][j]for j in J]for i in I]for t,J in enumerate((A,B,W))]
 n=len(A[0]);b=len(B[0]);c=len(W[0]);rec=[]
 def row(u,J):return [sum(x*y for x,y in zip(A[i],u))for i in J]
 def mat(u,J):
  c0=row(u,J)
  return [[sum(c0[z]*B[i][k]*W[i][l]for z,i in enumerate(J)) for l in range(c)]for k in range(b)]
 def emit(mask,u,J):
  X=mat(u,J);r=rr(X)
  if r<=2:rec.append((mask,rowbasis([u]),r,rowbasis(ker(zip(*X),b)),rowbasis(ker(X,c))))
 for mask in range(1,1<<len(I)):
  J=list(members(mask));L=ker([A[i]for i in range(len(I))if i not in J],n)
  if not L:continue
  if any(all(sum(x*y for x,y in zip(A[i],v))==0 for v in L)for i in J):continue
  B0=[B[i]for i in J];W0=[W[i]for i in J];lb=rr(B0)+rr(W0)-len(J)
  if lb>2:continue
  if len(L)==1:emit(mask,L[0],J);continue
  cols=rowbasis(ker(B0,b));rows=rowbasis(ker(W0,c))
  if len(L)>2:
   rec.append((mask,rowbasis(L),lb,cols,rows));continue
  M,N=mat(L[0],J),mat(L[1],J);forms=list(zip(row(L[0],J),row(L[1],J)))
  typ,rts=classify(M,N,2,forms)
  for z in rts:emit(mask,L[1]if z is None else [x+z*y for x,y in zip(*L)],J)
  if typ!="finite":
   rec.append((mask,rowbasis(L),2,cols,rows))
   if lb<=1:
    typ1,r1=classify(M,N,1,forms)
    for z in r1:emit(mask,L[1]if z is None else [x+z*y for x,y in zip(*L)],J)
    if typ1!="finite":rec.append((mask,rowbasis(L),1,cols,rows))
 return n,b,c,rec
def main():
 d=json.loads(src.read_bytes());T=[d[k]for k in "uvw"];ls.fragments=refined
 Z=json.loads((D/"eight-signed-incidence.json").read_text())["unresolved"];g={};fail=[]
 for I in Z:
  v=next((v for a in range(3)if (v:=ls.common(T,I,a))),None)
  if v:g[str(I)]=v
  else:fail.append(I)
 print(json.dumps({"certificates":g,"unresolved":fail},indent=2))
if __name__=="__main__":main()
