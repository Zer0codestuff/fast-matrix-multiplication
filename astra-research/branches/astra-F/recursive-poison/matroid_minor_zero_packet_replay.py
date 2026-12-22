#!/usr/bin/env python3
"""Check an actual contraction (not just deletion) and the graphic regular control."""
from itertools import product,combinations
from pathlib import Path
import json
from prepare_and_replay import bits
from fano_zero_packet_certificate import dot,xor,span,rise,tangent,packet,L,W
P=Path(__file__).resolve().parent
def test(D,cols,n,da):
 T=xor(rise(x,n,n) for x in D)
 phi=xor(rise((u,1<<j,1<<j),n,n) for j,u in enumerate(cols))
 assert not T and not any(dot(phi,v) for v in tangent(D,(da,n,n)))
 h=0
 for a,b,c in D:
  t=sum((a&u).bit_count() for j,u in enumerate(cols) if (b&c)>>j&1)
  assert t%2==0;h+=t//2
 return {'shape':[da,n,n],'products':len(D),'carry_pairing':h,'all_tangent_columns_checked':len(D)*(da+2*n)}
# AG(3,2) consists of all eight columns of last coordinate one.
D0,H,A=packet(L,W);cols=[a+8 for a in range(8)]
Ds=[]
for x,w in H:
 wp=1|(w<<1)
 Ds.append((x,wp,wp))
 for j in bits(wp):Ds.append((x,1<<j,wp^(1<<j)))
E=test(Ds,cols,8,4)
assert E['carry_pairing']==9 and len(Ds)==35
# No Fano restriction: all seven-element subsets have rank four (contraction is essential).
for S in combinations(cols,7):
 assert len({xor(S[j] for j in bits(w)) for w in range(128)})==16
# Choose a small graphic TU control: reduced signed K4 vertex-edge incidence.
edges=list(combinations(range(4),2));C=[tuple(int(i==a)-int(i==b) for i in range(3)) for a,b in edges]
cols=[sum((u&1)<<i for i,u in enumerate(c)) for c in C]
L=0;k=0
for x,b,c in product(range(1,8),range(1,64),range(1,64)):
 if xor(cols[j] for j in bits(b&c)):continue
 if any(dot(x,cols[j]) for j in bits(b|c)):continue
 h=sum(sum(a for i,a in enumerate(C[j]) if x>>i&1) for j in bits(b&c))
 assert h%4==0
 L+=1;k+=bool(b&c)
out={'affine_cube_contraction':E,'K4_graphic_regular':{'legal_atoms':L,'overlapping_support_atoms':k,'all_pairings_zero_mod4':True}}
(P/'matroid_minor_zero_packet_replay_result.json').write_text(json.dumps(out,indent=2)+'\n')
print(out)
