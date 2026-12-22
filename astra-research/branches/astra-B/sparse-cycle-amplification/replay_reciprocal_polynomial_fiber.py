"""Exact small formal factor fibers and binary/ternary field margin checks."""
from itertools import product
from pathlib import Path
import json
HERE=Path(__file__).parent
def trim(x):
 x=list(x)
 while x and not x[-1]: x.pop()
 return x
def add(a,b,p):
 return trim(((a[i]if i<len(a) else 0)+(b[i]if i<len(b) else 0))%p
             for i in range(max(len(a),len(b))))
def neg(a,p):return trim(-x%p for x in a)
def mul(a,b,p):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,x in enumerate(a):
  for j,y in enumerate(b):c[i+j]=(c[i+j]+x*y)%p
 return trim(c)
def mod(a,b,p):
 if not b:raise ValueError('zero modulus')
 a=trim(a);l=pow(b[-1],-1,p)
 while len(a)>=len(b):
  k=len(a)-len(b);c=a[-1]*l%p
  for i,t in enumerate(b):a[k+i]=(a[k+i]-c*t)%p
  a=trim(a)
 return a
def pp(a,k,b,p):
 c=[1]
 while k:
  if k&1:c=mod(mul(c,a,p),b,p)
  k//=2;a=mod(mul(a,a,p),b,p)
 return c
def gcd(a,b,p):
 while b:a,b=b,mod(a,b,p)
 return a
def irred(q,p):
 h=len(q)-1;X=[0,1];v=X
 for k in range(1,h+1):
  v=pp(v,p,q,p)
  if k<=h//2 and len(gcd(q,add(v,neg(X,p),p),p))!=1:return False
 return v==X
def prime_poly(p,h):
 # The fixtures' known irreducibles are found by deterministic search.
 for v in product(range(p),repeat=h):
  g=list(v)+[1]
  if g[0] and irred(g,p):return g
 raise AssertionError('No irreducible')
def audit(p,L,d):
 Q=sorted(v+(1,)for v in product(range(p),repeat=L)if v[0]and irred(v+(1,),p))
 def reverse_normal(a):
  return tuple(x*pow(a[0],-1,p)%p for x in a[::-1])
 assert all(reverse_normal(a)in Q and reverse_normal(a)!=a for a in Q)
 B=[a for a in Q if a<reverse_normal(a)]
 h=L*len(B)+2*(d-1)+1
 g=prime_poly(p,h)
 def ff(a,b):return mod(mul(a,b,p),g,p)
 def ep(a,b):return add(a,b,p)
 theta=[0,1];t=ep(theta,pp(theta,p**h-2,g,p));U=[(1,)]
 for _ in range(1,d):U.append(tuple(ff(U[-1],t)))
 VV=set()
 for v in product(range(p),repeat=d):
  r=[]
  for a,b in zip(v,U,strict=True):r=ep(r,[a*u%p for u in b])
  VV.add(tuple(r))
 assert len(VV)==p**d
 def rev(a):return trim((list(a)+[0]*(h-len(a)))[::-1])
 seen=set();cross=set();F=set();N0=set();count=0
 for v in product((False,True),repeat=len(B)):
  Z=[1]
  for a,b in zip(v,B,strict=True):Z=mul(Z,b[::-1]if a else b,p)
  Y=[0]*(d-1)+Z
  assert len(Y)<h+1 and tuple(Y) not in seen;seen.add(tuple(Y))
  F.add(tuple(mul(Z,Z[::-1],p)))
  N0.add(tuple(ff(Y,rev(Y))))
  for z in VV:
   if not z:continue
   assert rev(ff(Y,z))==ff(rev(Y),z)
   v0=tuple(ff(rev(Y),z));assert v0 not in cross
   cross.add(v0);count+=1
 assert len(F)==len(N0)==1 and next(iter(N0))
 assert len(cross)==len(seen)*(p**d-1)==count
 return dict(p=p,h=h,odd_factor_degree=L,irreducible_count=len(Q),reciprocal_classes=len(B),
   directions=len(seen),symmetric_label_subspace=p**d,punctured_points=count,
   identical_formal_norms=len(F),identical_field_products=len(N0),fixture_modulus=g)
def main():
 U=[audit(2,5,3),audit(3,3,2)]
 for z in U:print(z,flush=True)
 (HERE/'MULTI-DIAGONAL-ALL-DEGREES-RECIPROCAL-FIBER-REPLAY.json').write_text(json.dumps(U,indent=2)+'\n')
if __name__=='__main__':main()
