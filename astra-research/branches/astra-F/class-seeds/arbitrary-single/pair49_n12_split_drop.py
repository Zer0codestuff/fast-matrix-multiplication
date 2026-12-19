#!/usr/bin/env python3
"""Drop a block isolated in two modes, full column rank in one of them."""
from pair49_shrink import *
from seed_removal_types import span_basis

def components(U):
    A={};par=list(range(len(U)))
    def find(j):
        if j==par[j]:return j
        par[j]=find(par[j]);return par[j]
    for j,u in enumerate(U):
        r=1<<j
        while u:
            p=u.bit_length()-1
            if p not in A:A[p]=(u,r);break
            x,y=A[p];u^=x;r^=y
        else:
            assert r>>j&1
            for i in bits(r):par[find(i)]=find(j)
    C=defaultdict(list)
    for j in range(len(U)):C[find(j)].append(j)
    return list(C.values())

def witness(T):
    n=len(T)
    A=tuple(tuple(t[m] for t in T) for m in range(3))
    C=[components(t) for t in A]
    g=[sum(1<<j for W in c if len(W)==1 for j in W) for c in C]
    for m in range(3):
        if not g[m]:continue
        for b in range(3):
            if b==m:continue
            for w in C[b]:
                if any(not g[m]>>j&1 for j in w):continue
                I=set(w);k=len(I)
                assert len(system_cols(A[m][j] for j in range(n) if j not in I))==len(system_cols(A[m]))-k
                assert len(system_cols(A[b][j] for j in range(n) if j in I))+len(system_cols(A[b][j] for j in range(n) if j not in I))==len(system_cols(A[b]))
                return m,b,w

if __name__=='__main__':
    n=int(sys.argv[1])
    F=(P/'full_binary_rank49_population_flips.in').read_text().splitlines();S=[tuple(map(int,l.split())) for l in F[1:50]]
    J=[tuple(map(int,l.split())) for l in (H/f'pair49_deep_removals_0_n{n}.txt').read_text().splitlines()]
    O=[];ct=Counter();z=Counter();good=Counter()
    for j,*r in J:
        I=list(bits(j));assert len(I)==n
        x=witness([S[k] for k in I])
        if x is None:z[tuple(r)]+=1;continue
        m,b,W=x
        O.append((j,m,b,sum(1<<I[k] for k in W)));ct[len(W)]+=1;good[tuple(r)]+=1
    print('closed',len(O),dict(ct),'shapes',dict(good),'remaining',sum(z.values()),dict(z),flush=True)
    (H/f'pair49_deep_removals_0_n{n}_split_drop.json').write_text(json.dumps({'tested':len(J),'closed':O,'counts':sorted(ct.items()),'remaining_shapes':sorted(z.items())},separators=(',',':'))+chr(10))
