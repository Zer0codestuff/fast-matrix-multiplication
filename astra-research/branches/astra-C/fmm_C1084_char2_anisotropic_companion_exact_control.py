#!/usr/bin/env python3
"""F2[u] denominator-cleared Laurent coefficient check for C1084."""
from itertools import permutations
import json
# Polynomials at u are encoded by bitset, used solely for symbolic coefficients.
def mul(a,b):
 z=0
 while b:
  if b&1:z^=a
  a<<=1;b>>=1
 return z
def prod(seq):
 z=1
 for a in seq:z=mul(z,a)
 return z
def add(seq):
 z=0
 for a in seq:z^=a
 return z
def nice(a):
 return '+'.join('1' if i==0 else 'u' if i==1 else f'u^{i}' for i in range(a.bit_length()) if a>>i&1) or '0'
def det(M):
 return add(prod(M[i][js[i]] for i in range(len(M))) for js in permutations(range(len(M))))
U=2
params=[0,1,U,4,U^1]
Mx=[]
checks=0
for l in params:
 d=U^mul(l,l);d2=mul(d,d)
 # Independently multiply the true dyad after clearing d^3.
 left=([d,0,0],[0,1,0],[0,l,0])
 right=([d2,0,0],[0,d,1],[0,mul(l,d),0])
 got=[[add(mul(x[j],y[k-j]) for j in range(k+1)) for x in left for y in right] for k in range(3)]
 Mx.append([d2,d,mul(l,d),1,l])
 # Claimed moment-basis coefficients after clearing d^2.
 B0=[d2,0,0,0,0,0,0,0,0]
 B1=[0,d,mul(l,d),d,0,0,mul(l,d),0,0]
 B2=[0,1,0,0,1,l,0,l,U^d]
 expected=[[mul(d,v) for v in x]for x in (B0,B1,B2)]
 assert got==expected,(l,d,got,expected)
 checks+=27
D=det(Mx)
assert D
print(json.dumps({'params':[nice(x) for x in params],'row_denominators':[nice(U^mul(l,l)) for l in params],'cleared_eval_det':nice(D),'terms':D.bit_count(),'coefficient_checks':checks},indent=2))
