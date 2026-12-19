#!/usr/bin/env python3
"""The two low-marginal C5 ten-removal minima missed by the quotient-two queue."""
from pair49_shrink import *

if __name__=='__main__':
    F=json.loads((H/'deep_removals_types_C5_n10_orbits.json').read_text())
    out=[]
    for i,d in enumerate(F):
        R=d['rank_type'];T=d['terms'];M=max(R)
        if M>=8:continue
        assert M==7
        m=min((k for k in range(3) if R[k]==7),key=lambda k:(R[(k+1)%3]+R[(k+2)%3],k));a,b=(m+1)%3,(m+2)%3
        inp=' '.join(map(str,[x for w in T for x in w]))+chr(10)
        C=[];log=[]
        for exe,w,p in [('deep_local_min64.run',9,1),('deep_local_fano_lowrank.run',10,0)]:
            v=time.monotonic()
            Z=subprocess.run([str(H/exe),*map(str,(m,R[a],R[b],M,w,10,1))],input=inp,encoding='utf-8',capture_output=True,check=True)
            L=Z.stdout.splitlines();assert L[-1].startswith('summary ')
            log.append((exe,L[-1],Z.stderr))
            (H/f'deep_n10_C5_low_min_{i}_{w}.log').write_text(Z.stdout+Z.stderr)
            for s in L:
                if not s.startswith('NEW '):continue
                Y=list(map(int,s.split()[1:]));k=Y.pop(0) if p else w
                t=tuple(tuple(Y[j:j+3]) for j in range(0,len(Y),3));assert len(t)==k
                assert xor_words(rank1(*x,R) for x in t)==xor_words(rank1(*x,R) for x in T)
                C.append(t)
            print(i,exe,L[-1],round(time.monotonic()-v,2),flush=True)
        assert tuple(sorted(map(tuple,T))) in C
        D={'type':i,'shape':R,'count':len(d['masks']),'mode':m,'summary':log,'solutions':C,'unique_min10':C==[tuple(sorted(map(tuple,T)))]}
        out.append(D)
        print(i,dict(Counter(map(len,C))),'unique min10',D['unique_min10'],flush=True)
        (H/'deep_n10_C5_low_min.json').write_text(json.dumps(out,separators=(',',':'))+chr(10))
