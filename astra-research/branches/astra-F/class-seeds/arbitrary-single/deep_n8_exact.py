#!/usr/bin/env python3
from global_pairspan_plane_rank3 import *
import subprocess
from pathlib import Path
C=json.loads((H/'seed_removed_8_types_no_full.json').read_text())
D=json.loads((H/'deep_n8_minimal.json').read_text())
ans=[]
for u in D:
    i=u['type']
    if len(sys.argv)>1 and i not in set(map(int,sys.argv[1:])):continue
    V=C[i]['terms'];R=C[i]['rank_type']
    m=min(u['results'],key=lambda x:(x['counts']['matrices'],x['counts']['rank1_hull'],x['counts']['eligible_planes']))['mode']
    cmd=[str(H/'deep_n8_exact.run'),str(m),str(R[(m+1)%3]),str(R[(m+2)%3])]
    inp=' '.join(str(x) for r in V for x in r)+'\n';t0=time.monotonic()
    P=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
    (H/f'deep_n8_exact_{i}.log').write_text(P.stdout)
    L=P.stdout.splitlines();Z=[]
    for l in L:
        if not l.startswith('NEW '):continue
        X=list(map(int,l.split()[1:]));S=tuple(tuple(X[k:k+3]) for k in range(0,27,3));assert all(all(x) for x in S) and len(S)==9
        assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
        assert not {tuple(x) for x in V}&set(S)
        Z.append(S)
    ans.append({'type':i,'mode':m,'summary':L[-1],'candidates':Z})
    t=H/('deep_n8_exact'+('_'+'_'.join(sys.argv[1:]) if len(sys.argv)>1 else '_all')+'.json')
    t.write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print(i,m,L[-1],'seconds',round(time.monotonic()-t0,2),flush=True)
