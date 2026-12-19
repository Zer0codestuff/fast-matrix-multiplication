from pathlib import Path
import json
S=json.loads(Path('binary425-D167-seed-drop-kernel-input.json').read_text())['pool']
seen={tuple(sorted(t[2]for t in s['terms'])) for s in S}
Q=[]
N=0
for ln in Path('binary425-D171-tight-physical-subformats.log').read_text().splitlines():
 if not ln.startswith('survives '):continue
 N+=1
 z=ln.split();k,s,w=map(int,z[2:5])
 U=[list(t)for t in S[k]['terms']]
 U[s][2]=w
 T=tuple(sorted(t[2]for t in U))
 if T in seen:continue
 seen.add(T);Q.append({'seed':k,'changed_output_slot':s,'changed_output':w,'terms':U})
print('candidates counted',N,'unique output W after excluding all already audited',len(Q),flush=True)
Path('binary425-D173-untied-output-full-affine-input.json').write_text(json.dumps({'shape':[4,2,5],'pool':Q},separators=(',',':'))+'\n')
with Path('binary425-D173-untied-output-full-affine-input.txt').open('w')as f:
 print(len(Q),file=f)
 for r in Q:
  print('4 2 5 32',file=f)
  for a in range(3):
   for t in r['terms']:
    print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
