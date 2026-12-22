#!/usr/bin/env python3
"""Exact phased-Walsh Hermitian second moments in real/complex/quaternion cases."""
from fractions import Fraction as Q
from itertools import product,combinations
from pathlib import Path
import json
import numpy as np

def mul(x,y):
 a,b,c,d=x;e,f,g,h=y
 return (a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e)

def conj(x):return (x[0],-x[1],-x[2],-x[3])
def e(j):return tuple(int(i==j)for i in range(4))

def main():
 d=4;R=[]
 for b in (1,2,4):
  units=[tuple(s*t for t in e(j))for j in range(b)for s in (-1,1)]
  assert all(mul(x,conj(x))==e(0)for x in units)
  assert set(mul(x,y)for x,y in product(units,repeat=2))==set(units)
  # Hermitian test basis: real diagonal units, and each component of each paired off-diagonal entry.
  pairs=list(product(combinations(range(d),2),range(b)));r=d+len(pairs)
  tb=[]
  for ph in product(units,repeat=d):
   # These are 4*(row P row*) for a flat row of H/2 diag(phases).
   tb.append([1]*d+[2*mul(mul(ph[i],e(j)),conj(ph[k]))[0]for (i,k),j in pairs])
  T=np.array(tb,np.int64);S=T.T@T;F=np.zeros_like(S)
  for j in range(d):F[j,j]=16
  pm=Q(2,b*d+2)
  for i,j in product(range(r),repeat=2):
   got=pm*Q(int(F[i,j]),d*16)+(1-pm)*Q(int(S[i,j]),len(tb)*16)
   pq=Q(int(i==j))*(1 if i<d else 2)
   want=(b*int(i<d and j<d)+2*pq)/(d*(b*d+2))
   assert got==want
  f=Q(b*512+2*192,d**3*(b*d+2))
  R.append(dict(real_dimension=b,axis_mixture=str(pm),phase_words=len(tb),exact_test_basis_equalities=r*r,
                Frobenius_variance_factor=str(f),naive_real_products_per_field_leaf=b*b,
                given_48_recursive_field_products=True))
 assert [r['Frobenius_variance_factor']for r in R]==['7/3','11/5','19/9']
 Path('verify-D849-D850-division-algebra-design.json').write_text(json.dumps(R,indent=2)+'\n');print(json.dumps(R))
if __name__=='__main__':main()
