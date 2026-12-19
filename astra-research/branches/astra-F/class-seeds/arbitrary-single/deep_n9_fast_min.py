#!/usr/bin/env python3
from global_pairspan_plane_rank3 import *
import subprocess
C=json.loads((H/'deep_removals_types_AT47_n9.json').read_text());ans=[]
P=H/('deep_n9_fast_min'+('_'+'_'.join(sys.argv[1:]) if len(sys.argv)>1 else '_all')+'.json')
for i in (list(map(int,sys.argv[1:])) if len(sys.argv)>1 else range(len(C))):
    V=C[i]['terms'];R=C[i]['rank_type'];M=max(R)
    m=min((j for j in range(3) if R[j]==M),key=lambda j:(R[(j+1)%3],R[(j+2)%3]))
    w=M+2
    cmd=[str(H/'deep_local_min.run'),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(w),str(len(V)),'1']
    inp=' '.join(str(x) for r in V for x in r)+'\n';t0=time.monotonic()
    P0=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
    L=P0.stdout.splitlines();Z=[]
    for l in L:
        if not l.startswith('NEW '):continue
        k,*X=map(int,l.split()[1:]);S=tuple(tuple(X[j:j+3]) for j in range(0,3*k,3));assert all(all(x) for x in S) and len(S)==k
        assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
        Z.append(S)
    if w==9:assert tuple(sorted(map(tuple,V))) in Z
    ans.append({'type':i,'mode':m,'summary':L[-1],'decompositions':Z})
    P.write_text(json.dumps(ans,separators=(',',':'))+'\n')
    print(i,m,L[-1],'counts',dict(Counter(map(len,Z))),'seconds',round(time.monotonic()-t0,2),flush=True)
