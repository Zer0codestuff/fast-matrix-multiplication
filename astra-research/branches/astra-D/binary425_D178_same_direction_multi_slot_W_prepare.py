from binary425_D109_single_axis_tangent import *
from pathlib import Path
from collections import Counter
import json
S=json.loads(Path('binary425-D167-seed-drop-kernel-input.json').read_text())['pool']
A=json.loads(Path('binary425-D173-untied-output-full-affine-input.json').read_text())['pool']
B=json.loads(Path('binary425-D176-large-W-lift-input.json').read_text())['pool']
def key(T):return tuple(sorted(t[2]for t in T))
seen={key(r['terms']) for r in S+A+B}
out=[];N=Counter()
for h in range(2,5):
    L=Path(f'binary425-D177-one-direction-multi-slot-W-{h}.log').read_text().splitlines()
    assert not any(l.startswith('SUCCESS') for l in L)
    for l in L:
        if not l.startswith('CANDIDATE '):continue
        _,k,d,m=l.split();k,d,m=map(int,(k,d,m));N[h]+=1
        Z=[list(t)for t in S[k]['terms']]
        assert d==S[k]['initial_deleted'][2] and m.bit_count()==h
        for i in bits(m):Z[i][2]^=d;assert Z[i][2]
        T=key(Z)
        if T in seen:continue
        seen.add(T);out.append({'terms':Z,'seed':k,'width':h,'slot_mask':m,'direction':d})
print('all candidates',N,'unique fresh W',len(out),flush=True)
Path('binary425-D178-multi-slot-W-input.json').write_text(json.dumps({'shape':[4,2,5],'pool':out},separators=(',',':'))+'\n')
with Path('binary425-D178-multi-slot-W-input.txt').open('w')as f:
    print(len(out),file=f)
    for r in out:
        print('4 2 5 32',file=f)
        for a in range(3):
            for t in r['terms']:
                print(*((t[a]>>j)&1 for j in range((8,10,20)[a])),file=f)
