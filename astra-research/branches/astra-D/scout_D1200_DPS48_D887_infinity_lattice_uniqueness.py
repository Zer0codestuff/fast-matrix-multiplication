#!/usr/bin/env python3
"""Check all possible rank-one rescaling choices at the D887 infinity lattice."""
from pathlib import Path
src=Path('scout_D1198_DPS48_D887_canonical_infinity.py').read_text()
exec(src[:src.index('O=[]')].replace("QQ(sys.argv[1])if len(sys.argv)>1 else QQ(0)","QQ(0)"))
import json
O=[]
for a in [0,2]:
    L,R0=source(a,'L_channels'),source(a,'R_channels')
    C=[]
    for i,j in product(range(32),repeat=2):
       x=sum((z*y for z,y in zip(R0[i],L[j])),zero)
       if x:C.append((i,j,ord0(x)))
    score=[0]*32
    for _ in range(32):
       n=0
       for i,j,z in C:
          if score[j]>score[i]+z:score[j]=score[i]+z;n+=1
       if not n:break
    else:raise ValueError(('negative cycle',a))
    V=[(i,j)for i,j,z in C if z+score[i]-score[j]==0]
    B=[{j for i0,j in V if i0==i}|{i}for i in range(32)]
    for k in range(32):
       for i in range(32):
          if k in B[i]:B[i]|=B[k]
    groups=sorted(set(tuple(j for j in sorted(B[i])if i in B[j])for i in range(32)))
    print(a,[len(g)for g in groups],sum(map(len,groups)),groups,flush=True)
    O.append(dict(a=a,reduced_zero_edges=V,strong_components=groups))
fn=Path('scout-D1200-DPS48-D887-infinity-lattice-uniqueness.json')
s=json.dumps(O,indent=2)+'\n';fn.write_text(s)
print(sha256(s.encode()).hexdigest())
