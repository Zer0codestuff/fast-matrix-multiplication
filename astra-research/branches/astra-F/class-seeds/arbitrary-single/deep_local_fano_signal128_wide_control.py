#!/usr/bin/env python3
from pair49_shrink import *
from random import Random
if __name__=='__main__':
    rng=Random(139187)
    for it,p in enumerate((5,6,7)):
        R=(9,9+it%2,9);w=R[2]+3
        labels=list(range(1,p+1))+[1,2,4,1][:9-p]+[0]*3
        assert len(labels)==w
        K=list(system_cols(x for x in range(1,1<<w) if not xor_words(labels[j] for j in bits(x))).values())
        C=[sum(1<<j for j,z in enumerate(K) if z>>i&1) for i in range(w)]
        assert len(K)==9 and all(C)
        while True:
            A=[rng.randrange(1,1<<R[0]) for _ in C];B=[rng.randrange(1,1<<R[1]) for _ in C]
            if len(system_cols(A))<R[0] or len(system_cols(B))<R[1]:continue
            if len(system_cols(sum(b<<(R[1]*j) for j in bits(a)) for a,b in zip(A,B)))==w:break
        T=tuple(sorted(zip(A,B,C)));allowed=[sorted(set(U)|set(rng.sample(range(1,1<<r),24))) for U,r in zip((A,B,C),R)]
        s=' '.join(map(str,[z for x in T for z in x]+[z for X in allowed for z in (len(X),*X)]))+chr(10)
        P=subprocess.run([str(H/'deep_local_fano_signal128.run'),'2',*map(str,(*R,w,w,1)),'filters'],
                         input=s,encoding='utf-8',capture_output=True,check=True)
        M=[];L=P.stdout.splitlines();assert L[-1].startswith('summary ')
        for l in L:
            if l.startswith('NEW '):
                z=list(map(int,l.split()[1:]));X=tuple(tuple(z[j:j+3]) for j in range(0,len(z),3))
                assert len(X)==w and xor_words(rank1(*x,R) for x in X)==xor_words(rank1(*x,R) for x in T)
                M.append(X)
        assert T in M
        print(p,R,len(M),P.stderr.strip().replace('\n','; '),flush=True)
