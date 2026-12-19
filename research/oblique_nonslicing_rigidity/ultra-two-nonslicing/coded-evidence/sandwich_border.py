"""Check Laurent coefficients of the three-call proper-sandwich degeneration exactly."""
from fractions import Fraction as Q
from itertools import product
import json

def test(a,b,c,s,r):
 cc=(-1,0,1);groups=[(0,1)]*a+[(0,2)]*b+[(1,2)]*c;m=len(groups);hits=[0,0,0]
 for u,(i,j) in enumerate(groups):
  p=[Q(0)]*3;p[i]=Q(1,cc[i]-cc[j]);p[j]=-p[i]
  for y,z in product(range(2*r),repeat=2):
   # Build W_i(t) from its explicit column and row factors, keeping Laurent powers −1,0,1.
   poly=[Q(0)]*3
   for l,d in enumerate(cc):
    if not p[l]:continue
    for h in range(r):
     A=(1,0) if y==h else (d,1) if y==r+h else (0,0)
     B=(d,1) if z==h else (1,0) if z==h+r else (0,0)
     poly[A[1]+B[1]]+=p[l]*A[0]*B[0]
   assert poly==[0,int(y==z),(cc[i]+cc[j])*int(y==z+r)]
   for e in range(3):hits[e]+=bool(poly[e])
 # V contributes an independent identity tensor; off-diagonal U or V coefficients vanish.
 return dict(target=[m,s,2*r],calls=[[a+b,s,r],[a+c,s,r],[b+c,s,r]],full_laurent_operator_entries=3*(m*s*2*r)**2,physical_diagonal_U_nonzeros_by_power=hits)
print(json.dumps([test(*args) for args in [(1,1,1,1,1),(1,5,1,7,4),(2,3,4,5,3),(4,2,7,2,5)]],indent=2))
