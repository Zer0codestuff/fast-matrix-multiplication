#!/usr/bin/env python3
import json,sys
from pathlib import Path
from collections import Counter
c=int(sys.argv[1]);s0,s=sys.argv[2:4]
def read(s):
 return {tuple(t[:5]):set(t[5:]) for l in open(f'strassen_nested_quota4_nine_triangle_network_{s}_m0.txt') if (t:=list(map(int,l.split())))[4]==c}
A={k:v for k,v in read(s0).items() if v};B=read(s);assert A.keys()==B.keys() and all(v<=A[k] for k,v in B.items())
N=Counter()
for (i,*_,c),v in B.items():N[i,c]+=len(v)
D={(i,k):w for i,k,w in json.load(open('strassen_nested_quota4_nine_tiled_live_preF'+(sys.argv[4] if len(sys.argv)>4 else '150')+'.json'))['cells'] if k==c}
Z={k:w for k,w in D.items() if not N[k]}
print(c,'maps',sum(map(len,A.values())),'tested gauge rows',len(A),'positive',sum(N.values()),'closed',len(Z),sum(Z.values()),Z)
print('remaining per baseline cell',sorted(N.items()))
Path(f'strassen_nested_quota4_nine_triangle_network_{s}_closed_m0.json').write_text(json.dumps(sorted(Z),separators=(',',':'))+'\n')
