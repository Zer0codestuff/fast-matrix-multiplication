import json
from itertools import product
from pathlib import Path
src=Path('scout_D1133_DPS48_split_tenth_packet_tangent.py').read_text()
exec(src[:src.index("D=json.loads")])
q=[]
for p,w in [(13,4),(109,64)]:
 assert (w*w-w+1)%p==0
 for a in range(3):
  for s in range(4):
   for j in range(48):
    q.append(' '.join(str((v0+w*v1)%p)for v0,v1 in V[a][j][s]))
Path('D1140-exact-split-rays.in').write_text('\n'.join(q)+'\n')
D=json.loads(Path('verify-D1128-DPS48-ten-sector-partition-final.json').read_text())['rows']
Path('D1140-critical-10-masks.in').write_text('\n'.join(str(sum(1<<j for j in x['K']))for x in D)+'\n')
