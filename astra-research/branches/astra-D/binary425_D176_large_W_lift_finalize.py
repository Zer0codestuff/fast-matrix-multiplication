from pathlib import Path
import json
from collections import Counter
S=json.loads(Path('binary425-D167-seed-drop-kernel-input.json').read_text())['pool']
A=json.loads(Path('binary425-D173-untied-output-full-affine-input.json').read_text())['pool']
def key(T):return tuple(sorted(t[2]for t in T))
seen={key(r['terms']) for r in S+A}
L=Path('binary425-D174-old-tight-cut-single-replacement-170-final.log').read_text().splitlines()
assert L[-1].startswith('SUMMARY ')
N=int(L[-1].split()[6])
C=Counter();out=[]
for l in L:
 if not l.startswith('CANDIDATE '):continue
 _,i,j,w=l.split();i,j,w=map(int,(i,j,w));C[i]+=1
 assert S[i]['terms'][j][2]!=w and w
 U=[list(t)for t in S[i]['terms']];U[j][2]=w
 T=key(U)
 if T in seen:continue
 seen.add(T);out.append({'terms':U,'k':i,'j':j,'w':w})
assert sum(C.values())==N,(sum(C.values()),N)
print('enumerated',N,'unique not previously tested',len(out),'by dropped seed',C,flush=True)
Path('binary425-D176-large-W-lift-input.json').write_text(json.dumps({'shape':[4,2,5],'pool':out},separators=(',',':'))+'\n')
with Path('binary425-D176-large-W-lift-input.txt').open('w')as f:
 print(len(out),file=f)
 for r in out:
  print('4 2 5 32',file=f)
  for a in range(3):
   for t in r['terms']:
    print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
