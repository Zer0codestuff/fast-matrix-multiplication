#!/usr/bin/env python3
"""Root-free polynomial representation of an exact three-slice decomposition."""
from endpoint import fixture
from three import *
from boundary import det,adj,pmul,polytrim,rem,gcd

def addp(A,B):return polytrim([a+b for a,b in itertools.zip_longest(A,B,fillvalue=0)])
def sc(A,x):return [a*x for a in A]
def ip(X,Y):
 P=[]
 for i,(x,y) in enumerate(zip(X,Y)):
  if not y:continue
  Q0=[Q(1)]
  for j,w in enumerate(X):
   if j!=i:Q0=pmul(Q0,[-Q(w,x-w),Q(1,x-w)])
  P=addp(P,sc(Q0,y))
 return P
def div(A,B):
 A=polytrim(A);B=polytrim(B);assert B
 out=[Q(0)]*max(0,len(A)-len(B)+1)
 while len(A)>=len(B):
  j=len(A)-len(B);v=A[-1]/B[-1];out[j]=v
  for i,t in enumerate(B):A[i+j]-=v*t
  A=polytrim(A)
 return out,A
def pinv(A,h):
 R=h;S=rem(A,h);X=[];Y=[Q(1)]
 while S:
  q,t=div(R,S);R,S=S,t;X,Y=Y,rem(addp(X,sc(pmul(q,Y),-1)),h)
 assert len(R)==1
 return sc(X,1/R[0])

def output(A,B,z):
 n=len(A);E,F=z["extension"];r=len(E);X=[];dets=[];adjs=[]
 for t in range(2*r+1):
  M=sub([[Q(t if i==j else 0)for j in range(r)]for i in range(r)],E);d=det(M)
  if d:
   X.append(t);dets.append(d);adjs.append(adj(M))
   if len(X)==r+1:break
 assert len(X)==r+1
 h=ip(X,dets);assert len(h)==r+1 and h[-1]==1
 deriv=[j*a for j,a in enumerate(h)if j];s=pinv(deriv,h)
 mm0=lambda a,b:rem(pmul(a,b),h)
 PP=[[mm0(ip(X,[M[i][j]for M in adjs]),s)for j in range(r)]for i in range(r)]
 lam=[]
 for i,j in itertools.product(range(r),repeat=2):lam=addp(lam,sc(PP[j][i],F[i][j]))
 D=[row[:n]for row in PP[:n]]
 for t in range(2*r*(n-1)+1):
  u=[t**i for i in range(n)]
  v=[];w=[]
  for i in range(n):
   x=[];y=[]
   for j in range(n):x=addp(x,sc(D[i][j],u[j]));y=addp(y,sc(D[j][i],u[j]))
   v.append(x);w.append(y)
  h0=[]
  for a,b in zip(u,v):h0=addp(h0,sc(b,a))
  if len(gcd(h,h0))==1:break
 else:raise ValueError("some projected projector is zero")
 w=[mm0(a,pinv(h0,h))for a in w]
 trc=[Q(r)]
 for i in range(1,r):
  trc.append(-i*h[r-i]-sum(h[r-j]*trc[i-j]for j in range(1,i)))
 def trace(p):return sum(a*b for a,b in zip(p,trc))
 for i,j in itertools.product(range(n),repeat=2):
  d=mm0(v[i],w[j]);assert d==D[i][j]
  assert trace(d)==int(i==j) and trace(mm0(d,[Q(0),Q(1)]))==A[i][j] and trace(mm0(d,lam))==B[i][j]
 return {"characteristic_polynomial":h,"a":[[Q(1)],[Q(0),Q(1)],lam],"b":v,"c":w,"checked_tensor_coefficients":3*n*n,"rational_moment_parameter":t}
def main():
 E,F,e=fixture(9,2,1531);A=[r[:9]for r in E[:9]];B=[r[:9]for r in F[:9]]
 z=joint(A,B,1);assert z["status"]=="commuting extension"
 print(json.dumps(output(A,B,z),default=str,indent=2))
if __name__=="__main__":main()
