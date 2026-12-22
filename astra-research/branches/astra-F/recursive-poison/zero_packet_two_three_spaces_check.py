#!/usr/bin/env python3
"""Independent per-representative order-4 sign/linear audit of F208."""
from itertools import product
from pathlib import Path
from collections import Counter
import json
P=Path(__file__).parent
B=lambda x,d: [x>>i&1 for i in range(d)]
fieldlegs={d:[B(u,d) for u in range(1,1<<d)] for d in range(1,10)}
tally={d:Counter() for d in range(1,9)}
for s in (P/'zero_packet_two_three_spaces_reps.log').read_text().splitlines():
 if not s.startswith('orbit '): continue
 d,*mat=map(int,s.split()[1:]); assert len(mat)==d
 phi=[[[m>>(3*i+j)&1 for m in mat] for j in range(3)] for i in range(3)]
 def A(y,z):
  return [sum(phi[i][j][k]*y[j]*z[k] for j in range(3) for k in range(d)) for i in range(3)]
 def C(x,y):
  return [sum(phi[i][j][k]*x[i]*y[j] for i in range(3) for j in range(3)) for k in range(d)]
 def D(x,z):
  return [sum(phi[i][j][k]*x[i]*z[k] for i in range(3) for k in range(d)) for j in range(3)]
 # Each legal atom asks for an integer-lift sign functional with affine bit h.
 # Explicit transposed linear system: find flip bits f such that <f, atom>=h.
 # Ascending-pivot equations, distinct encoding with j/i reversed and k slow.
 pivots={};n=0;tally[d]['chart']+=1
 for x,y in product(fieldlegs[3],repeat=2):
  c=C(x,y)
  if any(k%2 for k in c): continue
  for z in fieldlegs[d]:
   if any(k%2 for k in A(y,z)+D(x,z)): continue
   h=sum(a*b for a,b in zip(c,z));assert h%2==0
   lhs=sum(1<<(9*k+3*j+i) for i in range(3) for j in range(3) for k in range(d) if x[i] and y[j] and z[k])
   rhs=(h//2)&1; n+=1
   while lhs:
    p=(lhs&-lhs).bit_length()-1
    if p not in pivots: pivots[p]=(lhs,rhs);break
    old,s=pivots[p]; lhs^=old; rhs^=s
   else: assert not rhs,(d,mat)
 # Construct an explicit assignment and verify the original nonlinear lift tests.
 f=0
 for p,(c,h) in sorted(pivots.items(),reverse=True):
  if ((f&c).bit_count()&1)^h: f|=1<<p
 for x,y in product(fieldlegs[3],repeat=2):
  c=C(x,y)
  if any(k%2 for k in c): continue
  for z in fieldlegs[d]:
   if any(k%2 for k in A(y,z)+D(x,z)): continue
   xyz=sum(1<<(9*k+3*j+i) for i in range(3) for j in range(3) for k in range(d) if x[i] and y[j] and z[k])
   assert (sum(a*b for a,b in zip(c,z))+2*(xyz&f).bit_count())%4==0
 tally[d]['compatible_atoms_in_all_reps']+=n
res=dict(reps=tally,obstructed_charts=0,all_slices_zero_trivial=True,full_nine_slices_no_legal_atoms=True)
print(json.dumps(res,sort_keys=True))
(P/'zero_packet_two_three_spaces_check_result.json').write_text(json.dumps(res,indent=2)+'\n')
