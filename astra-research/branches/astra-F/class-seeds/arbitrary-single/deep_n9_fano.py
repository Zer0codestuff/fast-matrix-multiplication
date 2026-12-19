#!/usr/bin/env python3
from global_pairspan_plane_rank3 import *
import subprocess
C=json.loads((H/'deep_removals_types_AT47_n9.json').read_text())
ans=[]
for i in map(int,sys.argv[1:]):
    V=C[i]['terms'];R=C[i]['rank_type'];M=max(R)
    m=min((j for j in range(3) if R[j]==M),key=lambda j:(R[(j+1)%3],R[(j+2)%3]))
    w=M+3
    cmd=[str(H/'deep_local_fano.run'),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(w),str(len(V)),str(int(w==len(V)))]
    inp=' '.join(str(x) for r in V for x in r)+'\n';t0=time.monotonic()
    P=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
    (H/f'deep_n9_fano_{i}.log').write_text(P.stdout)
    L=P.stdout.splitlines();Z=[]
    for l in L:
        if not l.startswith('NEW '):continue
        X=list(map(int,l.split()[1:]));S=tuple(tuple(X[k:k+3]) for k in range(0,3*w,3));assert all(all(x) for x in S) and len(S)==w
        assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
        if w>len(V):assert not {tuple(x) for x in V}&set(S)
        Z.append(S)
    ans.append({'type':i,'mode':m,'summary':L[-1],'candidates':Z})
    t=H/('deep_n9_fano_'+'_'.join(sys.argv[1:])+'.json')
    t.write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print(i,m,L[-1],'seconds',round(time.monotonic()-t0,2),flush=True)
