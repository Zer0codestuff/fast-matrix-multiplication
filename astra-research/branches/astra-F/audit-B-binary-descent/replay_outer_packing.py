#!/usr/bin/env python3
"""Independent outer packing, subfield and ordered base-tape replay."""
import json
from pathlib import Path
from random import Random
P=Path(__file__).parent
def bd(x):return x.bit_length()-1
def rem(x,m):
 n=bd(m)
 while bd(x)>=n:x^=m<<(bd(x)-n)
 return x
def gcd(a,b):
 while b:a,b=b,rem(a,b)
 return a
def exps(e):
 return [p for p in range(2,e+1) if e%p==0 and all(p%q for q in range(2,p))]
def mul(a,b,f):
 v=0
 while b:
  if b&1:v^=a
  a<<=1;b>>=1
 return rem(v,f)
def powr(a,n,f):
 out=1
 while n:
  if n&1:out=mul(out,a,f)
  a=mul(a,a,f);n>>=1
 return out
def irr(e,f):
 assert bd(f)==e and powr(2,1<<e,f)==2
 assert all(gcd(f,powr(2,1<<(e//p),f)^2)==1 for p in exps(e))
def rprod(x,y):
 out=0
 for i in range(2):
  for j in range(2):
   c=0
   for k in range(2):c^=((x>>(2*i+k))&(y>>(2*k+j))&1)
   out|=c<<(2*i+j)
 return out
def bits(x):
 while x:
  z=x&-x;yield bd(z);x^=z
def module_mult(a,b,coeff,e):
 r=[0]*e
 for i,x in enumerate(a):
  if not x:continue
  for j,y in enumerate(b):
   if y:
    v=rprod(x,y)
    for k in bits(coeff[i][j]):r[k]^=v
 return r
def central(a,s,e,f):
 t=[0]*e
 for i,x in enumerate(a):
  if x:
   for j in bits(mul(s,1<<i,f)):t[j]^=x
 return t
def fixture(n,b,w,l,f):
 e=bd(f);irr(e,f)
 assert e%l==0 and e>=b*b
 # In these fixtures the coefficient subfield is F16.
 roots=[x for x in range(1<<e) if powr(x,1<<l,f)==x]
 assert len(roots)==1<<l
 polyroot=next(x for x in roots if powr(x,4,f)^x^1==0)
 assert len({powr(polyroot,t,f) for t in range(15)})==15
 inv=powr(polyroot,(1<<e)-2,f)
 assert mul(polyroot,inv,f)==1
 c=[[mul(1<<i,1<<j,f) for j in range(e)] for i in range(e)]
 m=(n+b-1)//b
 rng=Random(n+b)
 A=[[rng.randrange(16) if i<n else 0 for j in range(w)] for i in range(b*m)]
 B=[[rng.randrange(16) if j<n else 0 for j in range(b*m)] for i in range(w)]
 indexed=set(range(b*b))
 terms=0;bad=0;alt=0
 for i in range(m):
  for j in range(m):
   acc=[0]*e; swapped=[0]*e
   for k in range(w):
    a0=[0]*e;b0=[0]*e
    for r in range(b):a0[r]=A[i+r*m][k]
    for s in range(b):b0[b*s]=B[k][j+s*m]
    ref=module_mult(a0,b0,c,e)
    altp=module_mult(central(a0,polyroot,e,f),central(b0,inv,e,f),c,e)
    assert ref==altp;alt+=1
    rev=module_mult(b0,a0,c,e)
    for p in range(e):acc[p]^=ref[p];swapped[p]^=rev[p]
   assert not any(acc[k] for k in range(e) if k not in indexed)
   for r in range(b):
    for s in range(b):
     z=0
     for k in range(w):z^=rprod(A[i+r*m][k],B[k][j+s*m])
     j0=r+b*s;assert z==acc[j0]; bad+=z!=swapped[j0];terms+=1
 return dict(n=n,block_side=m,b=b,e=e,coefficient_subfield=1<<l,padded_outputs=terms,ordered_swap_detected=bad,
             nonbinary_scalar_cancellation_tests=alt)

A=fixture(13,2,3,4,0x13)
B=fixture(22,3,5,4,0x1053)
C=fixture(27,3,4,4,0x1053)
# Boundary: deliberately violate e>=b^2. The highest real pair exponent wraps.
bad_f=0x11B;irr(8,bad_f)
assert mul(1<<2,1<<6,bad_f)!=1<<8
res=dict(fixtures=[A,B,C],short_degree_failure=True)
print(json.dumps(res,sort_keys=True))
(P/'replay_outer_packing_result.json').write_text(json.dumps(res,indent=2)+'\n')
