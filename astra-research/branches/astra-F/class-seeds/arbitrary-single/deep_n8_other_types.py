#!/usr/bin/env python3
"""Replay F56 for non-AT47 seeds, transferring identical relation-code types."""
from global_pairspan_plane_rank3 import *
import subprocess,itertools
N=('AT47','KM47','C3','C4','C5')
old0=set();seen={}
for v in json.loads((H/'deep_removals_types_AT47_n8.json').read_text()):old0.add(tuple(map(tuple,v['relations'])))
P=H/'deep_n8_other_types_all.json'
A=json.loads(P.read_text()) if P.exists() else {}
for n in sys.argv[1:] or N[1:]:
    F=H/f'deep_removals_types_{n}_n8.json'
    C=json.loads(F.read_text())
    for i,x in enumerate(C):
        key=tuple(map(tuple,x['relations']));s=';'.join(','.join(map(str,v)) for v in key)
        if s in A:
            A[s]['appearances'][n]=[i,len(x['masks'])]
            continue
        if key in old0:
            A[s]={'status':'exact AT47 F56 transfer','appearances':{n:[i,len(x['masks'])]}}
            continue
        V=x['terms'];R=x['rank_type'];M=max(R)
        if M!=6:
            A[s]={'status':'unresolved shape','appearances':{n:[i,len(x['masks'])]}}
            continue
        def choose(m):
            a,b=(m+1)%3,(m+2)%3
            def dyad(x,y):return sum(y<<(R[b]*k) for k in bits(x))
            L=[xor_words(dyad(x[a],x[b]) for x in V if x[m]>>j&1) for j in range(R[m])]
            c=0
            for y in range(1,1<<len(L)):
                w=xor_words(L[j] for j in bits(y))
                c+=len({(w>>(R[b]*j))&((1<<R[b])-1) for j in range(R[a])}-{0})==1
            return ((1<<R[a])-1)*((1<<R[b])-1),c
        m=min((j for j in range(3) if R[j]==M),key=choose);t0=time.monotonic()
        def run(binary,want,flag):
            cmd=[str(H/binary),str(m),str(R[(m+1)%3]),str(R[(m+2)%3]),str(M),str(want),str(len(V)),str(flag)]
            inp=' '.join(str(x) for r in V for x in r)+'\n'
            P0=subprocess.run(cmd,input=inp,encoding='utf-8',capture_output=True,check=True)
            L=P0.stdout.splitlines();Z=[]
            for l in L:
                if not l.startswith('NEW '):continue
                k=want
                vals=list(map(int,l.split()[1:]))
                if flag:k=vals.pop(0)
                S=tuple(tuple(vals[j:j+3]) for j in range(0,3*k,3));assert all(all(x) for x in S) and len(S)==k
                assert xor_words(rank1(*x,R) for x in S)==xor_words(rank1(*x,R) for x in V)
                Z.append(S)
            return L[-1],Z
        u,L=run('deep_local_min.run',8,1)
        if L!=[tuple(sorted(map(tuple,V)))]:
            A[s]={'status':'alternate minimal','appearances':{n:[i,len(x['masks'])]},'minimal':L,'summary':u}
            P.write_text(json.dumps(A,separators=(',',':'))+'\n')
            print(n,i,'alternate minimal',len(L),flush=True)
            continue
        v,Z=run('deep_local_fano_fast.run',9,0)
        A[s]={'status':'closed' if not Z else 'binary candidates','appearances':{n:[i,len(x['masks'])]},'mode':m,'minimal_summary':u,'fano_summary':v,'candidates':Z}
        P.write_text(json.dumps(A,separators=(',',':'))+'\n')
        print(n,i,A[s]['status'],v,'seconds',round(time.monotonic()-t0,2),flush=True)
    P.write_text(json.dumps(A,separators=(',',':'))+'\n')
    print(n,'checked all',len(C),flush=True)
