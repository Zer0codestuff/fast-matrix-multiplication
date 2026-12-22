"""Finite exact norm-circle trace selector and elementary Fourier identity."""
from collections import Counter
from itertools import product
from pathlib import Path
import json
from replay_reciprocal_polynomial_fiber import prime_poly,mod,mul,add
HERE=Path(__file__).parent
def prime_factors(n):
 v=[];k=2
 while k*k<=n:
  if n%k==0:
   v.append(k)
   while n%k==0:n//=k
  k+=1
 if n>1:v.append(n)
 return v
class F:
 def __init__(self,p,h):
  self.p=p;self.h=h;self.q=p**h;self.P=prime_poly(p,h)
  self.zero=();self.one=(1,)
  def decode(v):
   w=[]
   while v:w.append(v%p);v//=p
   return tuple(w)
  for v in range(2,self.q):
   g=decode(v)
   if self.exp(g,self.q-1)==self.one and all(self.exp(g,(self.q-1)//l)!=self.one for l in prime_factors(self.q-1)):
    self.g=g;break
  else:raise AssertionError
 def mul(self,a,b):return tuple(mod(mul(a,b,self.p),self.P,self.p))
 def sum(self,a,b):return tuple(add(a,b,self.p))
 def scale(self,a,k):return self.mul(a,((k%self.p),))
 def exp(self,g,k):
  s=self.one
  while k:
   if k&1:s=self.mul(s,g)
   g=self.mul(g,g);k//=2
  return s
 def tr(self,x):
  y=self.zero
  for _ in range(self.h):
   y=self.sum(y,x)
   x=self.exp(x,self.p)
  assert len(y)<=1
  return y[0] if y else 0
 def points(self,n,g):
  s=self.one
  for _ in range(n):
   yield s;s=self.mul(s,g)
  assert s==self.one

def choose(p,m,u):
 # d=1 gives constant-overhang replay, with all nonzero label signs.
 Q=F(p,2*m);r=p**m;theta=Q.exp(Q.g,r+1);cg=Q.exp(Q.g,r-1)
 roles=[(a,b)for a in range(1,p)for b in range(u)]
 basis=[Q.exp(theta,j) for j in range(len(roles))]
 assert p**len(roles)<=r**0.5/3+1e-10
 pts=list(Q.points(r+1,cg));assert len(set(pts))==r+1
 count={}
 for z in pts:
  key=tuple(Q.tr(Q.mul(v,z)) for v in basis)
  count[key]=z
 assert len(count)==p**len(roles)
 def selector(t):
  vals=[Q.tr(Q.mul(v,t))for v in basis]
  z=count[tuple((-v*pow(a,-1,p))%p for (a,b),v in zip(roles,vals,strict=True))]
  for a in range(1,p):
   d=Q.sum(t,Q.scale(z,a))
   assert all(Q.tr(Q.mul(v,d))==0 for (a0,b),v in zip(roles,basis,strict=True)if a0==a)
 for t in pts:selector(t)
 return dict(p=p,r=r,q=r*r,rhs_checks=len(count),circle_pts=len(pts),punctured_selectors=len(pts)* (p-1))

def fourier_identity(p,m):
 Q=F(p,2*m);r=p**m;circle=list(Q.points(r+1,Q.exp(Q.g,r-1)))
 sub=[Q.zero,*Q.points(r-1,Q.exp(Q.g,r+1))];arg=[Q.zero,*Q.points(r*r-1,Q.g)]
 cnt=0
 for a in sub[1:]:
  z=next(u for u in arg if u and Q.exp(u,r+1)==a)
  A=Counter(Q.sum(Q.mul(z,t),Q.exp(Q.mul(z,t),r))for t in circle)
  B=Counter(Q.sum(x,Q.mul(a,Q.exp(x,r-2)))for x in sub[1:])
  assert all(A[t]+B[t]==2 for t in sub)
  cnt+=len(sub)
 return dict(p=p,r=r,norm_trace_identities=cnt)

def main():
 O=dict(selectors=[choose(2,8,2),choose(3,6,1)],fourier=[fourier_identity(2,3),fourier_identity(3,2)])
 print(O,flush=True)
 (HERE/'MULTI-DIAGONAL-AFFINE-SUBEXP-DECODER-REPLAY.json').write_text(json.dumps(O,indent=2)+'\n')
if __name__=='__main__':main()
