#!/usr/bin/env python3
"""Standalone Fano-dual optimal 28-column zero packet and incidence replay."""
from itertools import product, permutations
from collections import Counter
import json
from pathlib import Path

def bits(x): return [i for i in range(x.bit_length()) if x>>i&1]
def X(xs):
 u=0
 for x in xs: u^=x
 return u
def rank(xs):
 b={}
 for x in xs:
  while x:
   k=x.bit_length()-1
   if k not in b: b[k]=x; break
   x^=b[k]
 return len(b)
def tensor(v):
 x,y,z=v
 return sum(1<<((7*i+j)*7+k) for i in bits(x) for j in bits(y) for k in bits(z))
def dot(x,y): return (x&y).bit_count()%2
L={sum(1<<(i-1) for i in range(1,8) if dot(x,i)) for x in range(8)}
W={x for x in range(128) if all(not dot(x,v) for v in L)}
basis=[x for x in sorted(W) if x]
B=[]
for x in basis:
 if rank(B+[x])>len(B): B.append(x)
assert len(B)==4
ev={x:X(B[j] for j in bits(x)) for x in range(16)}
pre={u:x for x,u in ev.items()}
a=[sum(((x>>j)&1)<<i for i,x in enumerate(B)) for j in range(7)]
lines={x for x in W if x.bit_count()==3}
assert len(lines)==7 and {127^x for x in lines}==L-{0}
central=[(pre[x],127^x,127^x) for x in sorted(lines)]
stars=[(pre[127^lam],1<<i,lam^(1<<i)) for lam in sorted(lines) for i in bits(lam)]
tape=central+stars
assert len(set(tape))==len(tape)==28
diag=[sum(1<<(7*i+j) for i in bits(x) for j in bits(y)) for x,y,z in central]
assert X(diag)==0 and rank(diag)==6
for i,j in permutations(range(7),2):
 ij=(1<<i)|(1<<j)
 eligible={x for x in W if x and not x&ij}
 fallback={x for x in eligible if x.bit_count()==3}
 direct={x for x in eligible if x.bit_count()==4}
 assert len(fallback)==2 and len(direct)==1 and X(fallback)==X(direct)
 assert X(direct)==127^next(x for x in lines if x&ij==ij)
n=Counter()
for x,y,z in tape:
 assert y&z in L and not ev[x]&(y|z)
 for i in bits(tensor((x,y,z))): n[i]+=1
assert all(x%2==0 for x in n.values())
phi=X(tensor((a[j],1<<j,1<<j)) for j in range(7))
J=[]
for t in tape:
 for leg,d in enumerate((4,7,7)):
  for k in range(d):
   v=list(t);v[leg]=1<<k
   J.append(tensor(v))
assert not any(dot(phi,v) for v in J)
carry=sum(n[k]//2 for k in bits(phi))
assert carry%2==1
res=dict(shape=[4,7,7],dual_cp_rank=7,terms=tape,term_count=len(tape),binary_coefficients=4*7*7,
 tangent_equations=len(J),jacobian_rank=rank(J),carry_pairing=carry,central_diagonal_rank=rank(diag),
 ordered_positions=42,max_direct_positions_per_term=2,max_fallback_positions_per_term=4,
 evaluation_basis=B,functional_columns=a)
out=Path(__file__).with_name('dual_fano_short_packet_result.json')
out.write_text(json.dumps(res,indent=2)+'\n')
print(json.dumps({k:v for k,v in res.items() if k!='terms'},sort_keys=True))
