#!/usr/bin/env python3
"""Independent direct bit-count replay of the retained 3×4×(5,6) kernels."""
from pathlib import Path
import json
from collections import Counter
P=Path(__file__).parent
checks=Counter(); atoms=Counter(); enough=Counter()
pc=int.bit_count
for s in (P/'zero_packet_34d_kernel_flags_charts.log').read_text().splitlines():
 if not s.startswith('chart '): continue
 d,capacity,pairs,count,*S=map(int,s.split()[1:]);assert len(S)==d
 # Evaluate each stationarity equation using its C-linear mask, then intersect
 # precomputed Boolean orthogonal sets rather than computing matrix M_z.
 def cv(u):return sum((pc(u&v)%2)<<j for j,v in enumerate(S))
 orth=[sum(1<<z for z in range(1,1<<d) if not pc(z&v)%2) for v in range(1<<d)]
 left=[None]+[[cv(sum(1<<(4*i+j) for i in range(3) if x>>i&1)) for j in range(4)] for x in range(1,8)]
 right=[None]+[[cv(y<<(4*i)) for i in range(3)] for y in range(1,16)]
 a=b=c=0;rows={}
 for x in range(1,8):
  for y in range(1,16):
   xy=sum(y<<(4*i) for i in range(3) if x>>i&1)
   if cv(xy):continue
   a+=1;Z=(1<<(1<<d))-2
   for v in left[x]+right[y]: Z&=orth[v]
   if not Z:continue
   b+=1
   ev=[pc(xy&v) for v in S]
   while Z:
    low=Z&-Z;z=low.bit_length()-1;Z^=low;c+=1
    h=sum(q for i,q in enumerate(ev) if z>>i&1);assert h%2==0;h=h//2%2
    t=sum(z<<(d*(3*j+i)) for i in range(3) for j in range(4) if x>>i&y>>j&1)
    while t:
     i=t&-t
     if i not in rows:rows[i]=(t,h);break
     w,u=rows[i];t^=w;h^=u
    else:assert not h
 assert (a,b,c)==(capacity,pairs,count),s
 checks[d]+=1;atoms[d]+=c;enough[d]+=b>=12
R=dict(charts=checks,legal_atoms=atoms,effective_capacity_checks=enough,obstructing=0)
print(json.dumps(R,sort_keys=True))
(P/'zero_packet_34d_kernel_flags_check_result.json').write_text(json.dumps(R,indent=2)+'\n')
