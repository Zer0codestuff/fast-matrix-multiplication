#!/usr/bin/env python3
"""Stream all K sets without storing the sets, then quotient the exact relation signatures."""
from seed_removal_types import *
from subprocess import run
from pathlib import Path
import math
def streaming(k,ns):
    pp=list(permutations(range(k)))
    G=[bytes(sum((a>>j&1)<<i for i,j in enumerate(p)) for a in range(1<<k)) for p in pp]
    O={};types={};J={};code={}
    perm_idx={p:i for i,p in enumerate(pp)}
    inverse=[perm_idx[tuple(p.index(j) for j in range(k))] for p in pp]
    def move(w,g):return tuple(sorted(g[z] for z in w))
    def codeinfo(w):
        if w not in code:
            c=min(move(w,g) for g in G)
            M=defaultdict(list)
            for p,g in enumerate(G):M[move(c,g)].append(inverse[p])
            for u,ps in M.items():code[u]=(c,len(M),tuple(ps))
        return code[w]
    def canon(D):
        if D not in O:
            if k<=7:
                V={tuple(sorted(move(w,g) for w in D)) for g in G}
                C=min(V)
                for x in V:O[x]=C
            else:
                Z=[codeinfo(w) for w in D]
                q=min(((-l,c) for c,l,p in Z))
                L=[]
                for j,(c,l,p) in enumerate(Z):
                    if (-l,c)!=q:continue
                    V=[w for i,w in enumerate(D) if i!=j]
                    for i in p:L.append((c,*tuple(sorted(move(w,G[i]) for w in V))))
                O[D]=min(L)
        return O[D]
    for n in ns:
        S=read(n)
        raw=H/f'stream_{n}_removed_{k}.raw'
        if '--reuse' in sys.argv and raw.exists():text=raw.read_text()
        else:
            L=run([str(H/'seed_removal_types_stream.run'),str(k)],input='47\n'+'\n'.join(' '.join(map(str,t)) for t in S)+'\n',capture_output=True,check=True,text=True)
            text=L.stdout;raw.write_text(text)
        hh,*rows=text.splitlines();three=hh.split();E=Counter();skipped=0
        assert len(rows)==int(three[3])
        for r in rows:
            vals=list(map(int,r.split()));num=vals[0];A0=[]
            for m in range(3):
                w=sum(x<<(64*j) for j,x in enumerate(vals[1+4*m:5+4*m]));A0.append((0,*tuple(bits(w))))
            w=tuple(sorted(A0));a=tuple(vals[13:])
            check=tuple(sorted(span_basis([S[i][m] for i in a]) for m in range(3)))
            assert check==w
            if '--no-full' in sys.argv and any(len(x)==1 for x in w):
                skipped+=num;continue
            c=canon(w);E[c]+=num
            if c not in types:
                D=[k-(len(w).bit_length()-1) for w in c]
                types[c]={'rank_type':D,'relations':c,'terms':coord(c,k),'witness':(n,a)}
        assert sum(E.values())+int(three[1])+skipped==math.comb(47,k)
        J[n]=E
        print(n,hh,'types',len(E),'enumerated_exceptional',sum(E.values()),'handled_full_marginal',skipped,flush=True)
        U=[]
        for c,x in sorted(types.items()):
            x['counts']={m:W[c] for m,W in J.items()}
            U.append(x)
        (H/(f'seed_removed_{k}_types'+('_no_full' if '--no-full' in sys.argv else '')+'.json')).write_text(json.dumps(U,separators=(',',':'))+'\n')
    print(k,'type count',len(U),flush=True)
if __name__=='__main__':streaming(int(sys.argv[1]),[x for x in sys.argv[2:] if not x.startswith('--')] or ('AT47','KM47','C3','C4','C5'))
