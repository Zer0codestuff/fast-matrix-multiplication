#!/usr/bin/env python3
"""Compute the exact physical output type of every orbit stitched in C++."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import json,sys
from strassen_nested_quota3_nine_code_utility import bits, xor, rank
m=int(sys.argv[1]) if len(sys.argv)>1 else 0
d=int(sys.argv[2]) if len(sys.argv)>2 else 6
stem=f'strassen_nested_quota3_nine_d{d}'
F=[list(map(int,l.split()))[2] for l in Path(f'strassen_nested_quota3_minimal_rank2_rectangle_m{m}.in').read_text().splitlines()[:7]]
R=[(i,j,k,(1<<x)|(1<<y)|(1<<(x^y))) for i,j,k in combinations(range(7),3) if not F[i]^F[j]^F[k]
   for x,y in combinations(range(1,16),2) if x^y>y]
assert len(R)==105
src=Path(stem+f'_stitch_geometry_m{m}.txt')
reps=[];shapes=Counter();classes=Counter();dis=Counter()
stitch=Path(stem+f'_stitch_geometry_m{m}.in').read_text().splitlines()
k=int(stitch[0].split()[0])
outer=[list(map(int,l.split())) for l in stitch[1:k+1]]
for l in src.read_text().splitlines():
 *f,w=map(int,l.split())
 p=tuple(sorted((rank(bits(u)) for u in f if u),reverse=True))
 assert sum(u.bit_count() for u in f)==10
 assert rank(xor(a<<(4*j) for j in bits(c)) for c,u in zip(F,f) for a in bits(u))==d
 best=max((f[i]&mask).bit_count()+(f[j]&mask).bit_count()+(f[k]&mask).bit_count() for i,j,k,mask in R)
 reps.append((f,w,best,p));classes[p,best]+=w;shapes[p]+=w;dis[w]+=1
J={'mode':m,'unique':sum(shapes.values()),'shapes':[(p,w) for p,w in sorted(shapes.items())],'outer':outer,'orbits':reps,
   'rectangle_intersections':[(p,w) for p,w in sorted(classes.items())]}
print('orbits',len(reps),dict(dis),'geometry',J['unique'])
out=Path(stem+f'_reduced_geometry_m{m}')
out.with_suffix('.json').write_text(json.dumps(J,separators=(',',':'))+'\n')
out.with_suffix('.in').write_text(src.read_text())
