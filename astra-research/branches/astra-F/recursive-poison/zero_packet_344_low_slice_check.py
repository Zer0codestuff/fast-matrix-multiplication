#!/usr/bin/env python3
"""Independent exact scalar and XOR replay of every nontrivially checked chart."""
import json
from pathlib import Path
P=Path(__file__).parent
n=legal=suff=0
for ln in (P/'zero_packet_344_low_slice_charts.log').read_text().splitlines():
 if not ln.startswith('chart '): continue
 A=[int(x) for x in ln.split()[1:]]; n+=1
 def dot(s,t):return (s&t).bit_count()%2
 def B(i,y,z):return sum(((A[i]>>(4*j+k))&1) for j in range(4) for k in range(4) if (y>>j)&(z>>k)&1)
 C=[tuple(B(i,y,z) for i in range(3)) for y in range(16) for z in range(16)]
 basis={};m=0
 for y in range(1,16):
  for z in range(1,16):
   e=C[16*y+z]
   if any(x%2 for x in e):continue
   for x in range(1,8):
    if any(sum(C[16*w+z][i] for i in range(3) if x>>i&1)%2 for w in (1,2,4,8)):continue
    if any(sum(C[16*y+w][i] for i in range(3) if x>>i&1)%2 for w in (1,2,4,8)):continue
    s=sum(e[i] for i in range(3) if x>>i&1);assert s%2==0
    q=sum(x<<(3*(4*k+j)) for j in range(4) for k in range(4) if y>>j&z>>k&1)
    h=s//2%2;m+=1
    while q:
     i=q&-q
     if i not in basis:basis[i]=(q,h);break
     w,u=basis[i];q^=w;h^=u
    else:assert not h
 legal+=m;suff+=m>=12
D=dict(charts=n,legal_atoms=legal,enough=suff,obstructing=0)
print(json.dumps(D,sort_keys=True))
(P/'zero_packet_344_low_slice_check_result.json').write_text(json.dumps(D,indent=2)+'\n')
