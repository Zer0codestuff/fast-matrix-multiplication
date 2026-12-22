#!/usr/bin/env python3
"""Independent full-coefficient mod-4 replay of masked repair extraction."""
from pathlib import Path
from random import Random
from itertools import combinations
import json
from prepare_and_replay import seeds,read,bits
Q=Path(__file__).resolve().parent
S=[(9,9,9),(1,10,12),(10,12,1),(5,3,8),(8,5,3),(3,8,5),(12,1,10)]
def k4(a,b):return sum(1<<(4*(2*(i//2)+j//2)+2*(i%2)+j%2) for i in bits(a) for j in bits(b))
Str=[tuple(k4(a,b) for a,b in zip(u,v)) for u in S for v in S]
def prod(a,b,c,n=64):
 return sum(c<<(n*n*i+n*j) for i in bits(a) for j in bits(b))
def xor(L):
 z=0
 for a in L:z^=a
 return z
def kron(a,b):return sum(b<<(16*i) for i in bits(a))
def target(n):
 return sum(1<<(n**4*(n*i+j)+n**2*(n*j+k)+n*k+i) for i in range(n) for j in range(n) for k in range(n))
def fused_target(A,B):
 r=0
 for u in bits(A):
  i,j,k=u//16,u//4%4,u%4
  for v in bits(B):
   a,b,c=v//256,v//16%16,v%16
   r^=1<<(4096*(16*i+a)+64*(16*j+b)+16*k+c)
 return r
def bitplane(T):
 A,B=0,0
 for X in T:B^=(A&X);A^=X
 return A,B
def contract(H,rows):
 out=0
 for u in rows:
  a,b,c=u//256,u//16%16,u%16
  P=4096*a+64*b+c
  for i in range(4):
   for j in range(4):
    Z=H>>(P+65536*i+1024*j)
    for k in range(4):
     if Z>>(16*k)&1:out^=1<<(16*i+4*j+k)
 return out
R=Random(673219)
DUAL=json.loads((Q/'common_dual_tests_result.json').read_text())
masks=[(0,), (1,2,3,6), (0,1,3,5,6), (0,1,2,3,4,5,6)]
out=[]
for k,p,_ in seeds:
 d=DUAL[k+'+strassen2']
 if d['liftable']:continue
 F=read(p)
 for X in masks:
  G=[tuple(kron(a,b) for a,b in zip(t,s)) for i,t in enumerate(S) for s in (F if i in X else Str)]
  A,B=bitplane(prod(*u) for u in G)
  assert A==fused_target(target(2),target(4))
  Y=xor(prod(*S[i],n=4) for i in X)
  assert contract(B,d['dual_rows'])==Y
  B1=B
  for t in G:
   for j in range(3):
    v=list(t);v[j]=R.getrandbits(64);B1^=prod(*v)
  assert contract(B1,d['dual_rows'])==Y
  out.append({'seed':k,'poisoned_slots':X,'products_before_repair':len(G),'binary_coeffs_verified':64**3,'raw_carry_weight':B.bit_count(),'target_mask_weight':Y.bit_count(),'projection_exact_after_arbitrary_factor_perturbations':True})
(Q/'mixed_mask_repair_replay_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,separators=(',',':')))
