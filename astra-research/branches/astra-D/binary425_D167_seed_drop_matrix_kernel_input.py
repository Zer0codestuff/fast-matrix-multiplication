"""Build exact one-deletion defect instances from verified stock rank33 candidates."""
from binary425_D109_single_axis_tangent import *
from pathlib import Path
H=json.loads(Path('binary425-D142-exact-oblique-rank33-pool.json').read_text())['pool']
r=[]
for p in sorted(Path('.').glob('binary425-D155-near-candidate-sat-*.jsonl')):
    for line in p.read_text().splitlines():
        z=json.loads(line);r.append(z)
out=[];seen=set()
for z in sorted(r,key=lambda z:z['order']):
    T=[tuple(t)for t in H[z['state']]['terms']]
    amp=T.pop(z['kill'])
    assert len(T)==32 and calc(T)^target==triple(amp)
    key=tuple(sorted(T))
    if key in seen:continue
    seen.add(key);out.append({'terms':T,'state':z['state'],'initial_deleted':amp,'kill':z['kill'],'order':z['order']})
print(len(out),flush=True)
Path('binary425-D167-seed-drop-kernel-input.json').write_text(json.dumps({'shape':[4,2,5],'pool':out},separators=(',',':'))+'\n')
with Path('binary425-D167-seed-drop-kernel-input.txt').open('w')as f:
    print(len(out),file=f)
    for r in out:
        print('4 2 5 32',file=f)
        for a in range(3):
            for t in r['terms']:
                print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
