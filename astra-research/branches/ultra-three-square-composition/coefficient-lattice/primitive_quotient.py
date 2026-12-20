#!/usr/bin/env python3
"""Integer left inversion of bounded polynomial multiplication by a primitive D."""
from fractions import Fraction
from itertools import product
import json
from math import gcd
from random import Random
from replay import ST,Blocks,quadrants,join,bez

def mul(A,B):
 C=[0]*(len(A)+len(B)-1)
 for i,a in enumerate(A):
  for j,b in enumerate(B):C[i+j]+=a*b
 return C

def power(D,L):
 P=[1]
 for _ in range(L):P=mul(P,D)
 return P

def prime_factors(x):
 x=abs(x);p=2
 while p*p<=x:
  if x%p==0:
   yield p
   while x%p==0:x//=p
  p+=1
 if x>1:yield x

def unit_rows(M,p):
 G={};rows=[]
 for i,row in enumerate(M):
  r=[v%p for v in row]
  for j in sorted(G):
   if r[j]:r=[(x-r[j]*y)%p for x,y in zip(r,G[j])]
  k=next((k for k,x in enumerate(r)if x),None)
  if k is None:continue
  q=pow(r[k],-1,p);G[k]=[(x*q)%p for x in r];rows.append(i)
  if len(G)==len(row):break
 assert len(G)==len(M[0]);return rows

def scaled_solution(A,b):
 n=len(A);W=[list(map(Fraction,row))+[Fraction(r)]for row,r in zip(A,b)];det=Fraction(1)
 for j in range(n):
  k=next(i for i in range(j,n)if W[i][j]);W[k],W[j]=W[j],W[k]
  if j!=k:det=-det
  a=W[j][j];det*=a;W[j]=[x/a for x in W[j]]
  for k in range(n):
   if k!=j and (c:=W[k][j]):W[k]=[x-c*y for x,y in zip(W[k],W[j])]
 q=[det*r[-1]for r in W]
 assert det.denominator==1 and all(x.denominator==1 for x in q)
 return int(det),list(map(int,q))

def functional(D,L,degree,u):
 assert D[-1] and gcd(*D)==1
 F=power(D,L);d=len(F)-1;n=degree+1
 M=[[F[i-j]if 0<=i-j<=d else 0 for j in range(n)]for i in range(d+n)]
 opts=[list(range(d,d+n))]+[unit_rows(M,p)for p in prime_factors(D[-1])]
 V=[0]*len(M);a=0;target=[u**j for j in range(n)]
 for rows in opts:
  det,c=scaled_solution(list(zip(*(M[i]for i in rows))),target)
  z,x,y=bez(a,det);V=[x*t for t in V];a=z
  for i,t in zip(rows,c):V[i]+=y*t
 assert a==1 and [sum(V[i]*M[i][j]for i in range(len(V)))for j in range(n)]==target
 return V

def execute(A,B,p,L,D):
 R=Blocks(p)
 def lin(seq):
  seq=list(seq);size=max((len(f)+len(z)-1 for f,z in seq),default=1);out=[[]for _ in range(size)]
  for f,z in seq:
   for i,x in enumerate(f):
    if x:
     for j,v in enumerate(z):out[i+j].append((x,v))
  out=[R.lin(v)for v in out]
  while len(out)>1 and out[-1]==R.z:out.pop()
  return tuple(out)
 def prod(a,b):
  out=[[]for _ in range(len(a)+len(b)-1)]
  for i,u in enumerate(a):
   for j,v in enumerate(b):out[i+j].append((1,R.prod(u,v)))
  return tuple(R.lin(w)for w in out)
 # G=[[D,u],[0,1]], adj(G)=[[1,-u],[0,D]], NG uses N=diag(1+u,1).
 # A_NG columns from original A via (D(1+u),0), (u(1+u),1).
 D1=mul(D,[1,1]);U=[0,1,1]
 def encode_matrix(Q,side):
  if side==0:return (lin(((D1,Q[0]),)),lin(((U,Q[0]),([1],Q[1]))),
                     lin(((D1,Q[2]),)),lin(((U,Q[2]),([1],Q[3]))))
  return (lin((([1],Q[0]),([0,-1],Q[2]))),lin((([1],Q[1]),([0,-1],Q[3]))),
          lin(((D,Q[2]),)),lin(((D,Q[3]),)))
 def mm(X,Y):
  n=len(X)//2
  if not n:return ((prod(X[0][0],Y[0][0]),),)
  X,Y=quadrants(X),quadrants(Y);W=[]
  def proj(A,e):return tuple(tuple(lin((([c],A[k][i][j])for k,c in enumerate(e)if c))for j in range(n))for i in range(n))
  X0,Y0=(tuple(tuple(tuple(encode_matrix([q[i][j]for q in Q],m)[k]for j in range(n))for i in range(n))
               for k in range(4))for m,Q in enumerate((X,Y)))
  for a,b,c in ST:W.append(mm(proj(X0,a),proj(Y0,b)))
  return join(tuple(tuple(tuple(lin((([s[2][q]],w[i][j])for s,w in zip(ST,W)if s[2][q]))for j in range(n))for i in range(n))for q in range(4)))
 X,Y=(tuple(tuple((v,)for v in row)for row in W)for W in (A,B));C=mm(X,Y)
 h=functional(D,L,L,0)
 assert all(len(z)<=len(h) or all(w==R.z for w in z[len(h):])for row in C for z in row)
 return tuple(tuple(R.lin(zip(h,z))for z in row)for row in C),R.count

def check_brent(D):
 def lin(V):
  W=[0]*max([len(f)for c,f in V],default=1)
  for c,f in V:
   for i,x in enumerate(f):W[i]+=c*x
  while len(W)>1 and not W[-1]:W.pop()
  return W
 D1=mul(D,[1,1]);U=[0,1,1]
 for i,j,k in product(range(4),repeat=3):
  R=[]
  for a,b,c in ST:
   A=lin([(a[i],D1 if i%2==0 else [1])]+([(a[i+1],U)]if i%2==0 else []))
   B=lin([(b[j],[1]if j<2 else D)]+([(b[j-2],[0,-1])]if j>=2 else []))
   R.append((c[k],mul(A,B)))
  expected=(D1 if i%2==0 else D)if i%2==j//2 and k==2*(i//2)+j%2 else [0]
  assert lin(R)==expected,(i,j,k,lin(R),expected)
 return 64

def main():
 D=[15,10,6];f=[]
 brent=check_brent(D)
 for L,degree,u in product((1,2,3,7,13),(0,1,6),(-2,0,9)):
  w=functional(D,L,degree,u);f.append(max(abs(a).bit_length()for a in w))
 r=Random(2357231);case=[]
 for L,p in product((1,2,3),(0,2,3,5,8,15)):
  n=1<<L
  A,B=(tuple(tuple(tuple(r.randrange(-6,7)for _ in range(4))for _ in range(n))for _ in range(n))for _ in range(2))
  W,c=execute(A,B,p,L,D);R=Blocks(p)
  Z=tuple(tuple(R.lin((1,R.prod(A[i][k],B[k][j]))for k in range(n))for j in range(n))for i in range(n))
  assert W==Z,(L,p)
  case.append((n,p,c))
 print(json.dumps({'Brent_polynomials':brent,'D_ascending':D,'linear_functionals':len(f),'largest_bits':max(f),'noncommuting_block_cases':case},sort_keys=True, indent=2))
if __name__=='__main__':main()
