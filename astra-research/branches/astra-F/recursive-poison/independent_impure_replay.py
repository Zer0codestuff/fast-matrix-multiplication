#!/usr/bin/env python3
"""Independent bit-plane replay of the contraction theorem (not an extrapolation from tests)."""
from pathlib import Path
from random import Random
import json
from prepare_and_replay import seeds,read,bits
W=64
def kron(a,b):return sum(b<<(4*j) for j in bits(a))
def simple(a,b,c,dim):
 return sum(c<<(dim*dim*i+dim*j) for i in bits(a) for j in bits(b))
def bitplane_add(lo,hi,t):return lo^t,hi^(lo&t)
def parity(seq):
 p=0
 for u in seq:p^=u
 return p
def mm(d):
 return [(1<<(i*d+j),1<<(j*d+k),1<<(k*d+i)) for i in range(d) for j in range(d) for k in range(d)]
def target(d):return parity(simple(*u,d*d) for u in mm(d))
def regroup(M):
 R=0;D=2
 for u in bits(M):
  a,b,c=u//64,(u//8)%8,u%8
  R|=1<<(4096*(a//4*4+a%4)+64*(b//4*4+b%4)+(c//4*4+c%4))
 return R
RND=Random(401763738)
allr={}
path=Path(__file__).resolve().parent
strassen=[(9,9,9),(1,10,12),(10,12,1),(5,3,8),(8,5,3),(3,8,5),(12,1,10)]
classic=mm(2);inner=target(2)
assert parity(simple(*u,4) for u in strassen)==inner
def tensor_target(A,B):
 t=0
 for i in bits(A):
  a,b,c=i//256,i//16%16,i%16
  for j in bits(B):
   d,e,f=j//16,j//4%4,j%4
   t^=1<<(W*W*(4*a+d)+W*(4*b+e)+4*c+f)
 return t
def phi(M,rows):
 out=0
 for i in rows:
  a,b,c=i//256,i//16%16,i%16
  for d in range(4):
   for e in range(4):
    x=M>>(W*W*(4*a+d)+W*(4*b+e)+4*c)&15
    out^=x<<(16*d+4*e)
 return out
for name,p,d in seeds:
 F=read(p);u=json.loads(d.read_text())['rows']
 G=[tuple(kron(x,y) for x,y in zip(t,s)) for j,t in enumerate(F) for s in (strassen if j%2 else classic)]
 L,H=0,0
 for t in G:L,H=bitplane_add(L,H,simple(*t,W))
 assert L==tensor_target(target(4),inner)
 assert phi(H,u)==inner
 # Independent general lifts over all grouped coordinates, not only perturbations of leaf bases.
 for k in range(6):
  H0=H
  for t in G:
   for j in range(3):
    v=list(t);v[j]=RND.getrandbits(W)
    H0^=simple(*v,W)
  assert phi(H0,u)==inner
 # Every dual projection gives the same target even though raw carries differ by thousands.
 allr[name]={'outer_products':len(F),'inner_algorithms':'alternating 8-product classical and rank7 Strassen',
             'products':len(G),'pair_eq_coordinates_checked':W**3,
             'arbitrary_grouped_lifts_replayed':6,'carry_nonzero':H.bit_count(),
             'projected_carry_rank1_terms_classical':inner.bit_count()}
for pkt in range(30):
 X=[]
 for n in range(12):
  a,aa,b,c=[RND.getrandbits(8) for j in range(4)]
  X+=list(simple(v,b,c,8) for v in (a,aa,a^aa))
 L,H=0,0
 for x in X:L,H=bitplane_add(L,H,x)
 assert not L
 assert parity(a&b for j,a in enumerate(X) for b in X[j+1:])==H
out={'sha_scope':'verified local seed/dual in checked_dual_certificates.json',
     'nonuniform_depth_two':allr,'zero_packet_hadamard_replays':30}
(path/'independent_impure_replay_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(json.dumps(out,separators=(',',':')))
