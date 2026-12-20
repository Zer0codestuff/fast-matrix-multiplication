"""Finite exact check supporting the potential classification of minimum colour covers."""
from itertools import product,permutations
from collections import Counter
from pathlib import Path
import json

def run(n):
    V=tuple(range(n));A=list(permutations(V,2));N=len(A);W={(i,j):k for k,(i,j)in enumerate(A)}
    edges=[tuple((m>>i)&1 for i in V)for m in range(1<<n)]
    # For 0/1 levels, f=c+p-q is Boolean on off-diagonals for only
    # these possible constants. Store all valid pairs exactly as bitmasks.
    O={}
    for i,j in product(range(len(edges)),repeat=2):
        X,Y=edges[i],edges[j];D=[X[u]-Y[v]for u,v in A]
        P={}
        for c in range(-1,3):
            if all(0<=c+a<=1 for a in D):P[c]=sum((c+a)<<k for k,a in enumerate(D))
        O[i,j]=P
    cov=set()
    for i,j,k in product(range(len(edges)),repeat=3):
        F,G,H=O[i,j],O[j,k],O[k,i]
        for c,f in F.items():
            for d,g in G.items():
                e=1-c-d
                if e in H:cov.add((f,g,H[e]))
    const=(1<<N)-1
    R=Counter()
    for F0,G0,H0 in cov:
        V0=(F0,G0,H0)
        if sorted(V0)==[0,0,const]:R['one_whole_leg']+=1;continue
        matched=False
        for a in range(3):
            p,q,r=(V0[(k+a)%3]for k in range(3))
            if r==0:
                Jp={v for u,v in A if (p>>W[u,v])&1}
                P0=sum(1<<W[u,v]for u,v in A if v in Jp);Q0=sum(1<<W[u,v]for u,v in A if u not in Jp)
                if (p,q)==(P0,Q0):R['split_by_shared_vertex']+=1;matched=True;break
            for z in V:
                P0=sum(1<<W[u,v]for u,v in A if z not in (u,v))
                Q0=sum(1<<W[u,v]for u,v in A if u==z)
                R0=sum(1<<W[u,v]for u,v in A if v==z)
                if (p,q,r)==(P0,Q0,R0):R['nonstar_plus_two_star_arms']+=1;matched=True;break
            if matched:break
        assert matched,V0
    assert dict(R)==dict(one_whole_leg=3,split_by_shared_vertex=3*((1<<n)-2),nonstar_plus_two_star_arms=3*n)
    J=dict(n=n,distinct_covers=len(cov),count=R,reasoning='proof reduces any minimum cover to Boolean potential levels; enumeration independent check of classified finite potential patterns')
    Path(f'B-E35-MINIMUM-DISTRIBUTED-HALF-COVERS-n{n}.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(5);run(6)
