#!/usr/bin/env python3
"""Independent legal-atom/carry check in sampled low-minimum-slice flagged duals."""
from pathlib import Path
import json
from collections import Counter
P=Path(__file__).parent
checks=Counter(); shape_atoms=Counter()
for ln in (P/'zero_packet_444_low_slice_audit_charts.log').read_text().splitlines():
 if not ln.startswith('audit '):continue
 rank,*M,n=map(int,ln.split()[1:]);assert len(M)==4
 def evals(y,z):return [sum((((A>>(4*j))&15)&z).bit_count() for j in range(4) if y>>j&1) for A in M]
 Y=tuple(range(1,16)); Pairs={(y,z):evals(y,z) for y in range(16) for z in range(16)}
 def s(x,h):return sum(u for j,u in enumerate(h) if x>>j&1)
 nc=0;rows={}
 for y in Y:
  for z in Y:
   h=Pairs[y,z]
   if any(x%2 for x in h):continue
   for x in Y:
    if any(s(x,Pairs[w,z])%2 or s(x,Pairs[y,w])%2 for w in (1,2,4,8)):continue
    ev=s(x,h);assert ev%2==0
    q=sum(x<<(4*(4*k+j)) for j in range(4) for k in range(4) if (y>>j)&(z>>k)&1)
    h2=ev//2%2;nc+=1
    while q:
     i=q&-q
     if i not in rows:rows[i]=(q,h2);break
     w,u=rows[i];q^=w;h2^=u
    else:assert not h2
 assert n==nc,ln
 checks[rank]+=1;shape_atoms[rank]+=n
out=dict(charts=checks,legal_atoms=shape_atoms,obstructing=0)
print(json.dumps(out,sort_keys=True))
(P/'zero_packet_444_low_slice_check_result.json').write_text(json.dumps(out,indent=2)+'\n')
