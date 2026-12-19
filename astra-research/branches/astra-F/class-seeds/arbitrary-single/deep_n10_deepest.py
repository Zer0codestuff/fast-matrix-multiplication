#!/usr/bin/env python3
"""Check up-to-ten minimal decompositions for the ten n10 profiles with rank max seven."""
from global_pairspan_plane_rank3 import *
import subprocess
C=json.loads((H/'deep_removals_types_AT47_n10_orbits.json').read_text())
P=H/'deep_n10_fast_min.journal.jsonl'
seen=set()
if P.exists():
    for l in P.read_text().splitlines():
        try:seen.add(json.loads(l)['type'])
        except json.JSONDecodeError:pass
with P.open('a') as f:
    for i,d in enumerate(C):
        V=d['terms'];R=d['rank_type'];M=max(R)
        if M!=7 or i in seen:continue
        m=min((j for j in range(3) if R[j]==M),key=lambda j:R[(j+1)%3]+R[(j+2)%3])
        t0=time.monotonic();Z=[]
        for mode,cs in [('deep_local_min64.run',M+2),('deep_local_fano_rankcap.run',M+3)]:
            cmd=[str(H/mode),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(cs),str(len(V)),'1']
            inp=' '.join(str(x) for r in V for x in r)+chr(10)
            P0=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
            L=P0.stdout.splitlines();assert L[-1].startswith('summary ')
            for l in L:
                if not l.startswith('NEW '):continue
                Y=list(map(int,l.split()[1:]))
                n=Y.pop(0) if mode=='deep_local_min64.run' else cs
                S=tuple(tuple(Y[j:j+3]) for j in range(0,3*n,3));assert all(all(x) for x in S) and len(S)==n
                assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
                Z.append(S)
            (H/f'deep_n10_deepest_{i}_{mode}.log').write_text(P0.stdout)
        assert tuple(sorted(map(tuple,V))) in Z
        u={'type':i,'mode':m,'summary':L[-1],'weight':len(d['masks']),'decompositions':Z}
        print(json.dumps(u,separators=(',',':')),file=f,flush=True)
        print(i,d['rank_type'],u['weight'],dict(Counter(map(len,Z))),round(time.monotonic()-t0,1),flush=True)
