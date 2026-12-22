#!/usr/bin/env python3
"""Independent exact grid diagnostics for the global-limit argument."""
from fractions import Fraction as F
from bisect import bisect_left
import json
from pathlib import Path


def table(grid,target):
    d=len(grid)
    out=[[0]*d for _ in range(d)]
    for i,a in enumerate(grid):
        for j,b in enumerate(grid):
            m=(a+b)/2
            k=bisect_left(grid,m)
            if grid[k]==m:
                ans=k
            else:
                x,y=m-grid[k-1],grid[k]-m
                ans=k-1 if x<y or (x==y and (k-1)%2==target) else k
            assert min(i,j)<=ans<=max(i,j)
            out[i][j]=ans
    return out


def checks(grid,tar):
    d=len(grid)
    tab=table(grid,tar)
    endpoint=one=trips=0
    worst=F(0)
    for i in range(d):
        for j in range(i,d):
            for a in range(i,j+1):
                for b in range(i,j+1):
                    hit=tab[a][b]
                    low=(a==b==i or i!=j and i%2==tar and {a,b}=={i,i+1})
                    high=(a==b==j or i!=j and j%2==tar and {a,b}=={j-1,j})
                    assert (hit==i)==low and (hit==j)==high
                    endpoint+=2
            if (i%2,j%2)==(tar,tar):
                def df(k): return max(grid[i]-grid[k],grid[k]-grid[j],F(0))
                for a in range(d):
                    if df(a)==0: continue
                    for b in range(i,j+1):
                        z=df(tab[a][b])/df(a)
                        assert z<1
                        worst=max(z,worst)
                        one+=1
                if j-i==2:
                    for m in range(1,10):
                        for u in range(m+1):
                            for v in range(m-u+1):
                                w=m-u-v
                                p=[u,v,w]
                                old=[0]*3
                                for a in range(3):
                                    for b in range(3):
                                        old[tab[i+a][i+b]-i]+=p[a]*p[b]
                                assert old==[u*u+2*u*v,v*v+2*u*w,w*w+2*v*w]
                                trips+=1
    for i in range(d):
        if i%2==tar: continue
        assert all(tab[i][j]!=i for j in range(d) if i!=j)
    return dict(n=d,target=tar,endpoints=endpoint,strict_one_defect=one,
                exact_triples=trips,worst_contraction=str(worst))


def symmetric_demo(grid,start):
    d=len(grid)
    mid=d//2
    tar=1-mid%2
    T=table(grid,tar)
    P=list(start)
    hist=[]
    assert P==P[::-1] and any(x for i,x in enumerate(P) if i!=mid)
    for k in range(1,14):
        Q=[0]*d
        for i,a in enumerate(P):
            for j,b in enumerate(P):
                Q[T[i][j]]+=a*b
        P=Q
        assert P==P[::-1]
        total=sum(P)
        ext=F(sum(p for i,p in enumerate(P) if abs(i-mid)>1),total)
        tv=(ext+sum(abs(F(P[i],total)-F(1,3)) for i in range(mid-1,mid+2)))/2
        hist.append(dict(depth=k,outside=float(ext),tv_from_uniform_triple=float(tv),
                         max_coefficient_bits=max(P).bit_length()))
    assert tv<F(1,10**20),float(tv)
    return hist


if __name__=='__main__':
    grids=([0,2,3,7,8,11,26],[4,5,6,7,8,10,12,14,16],
           [0,1,2,4,8,16,32,64,128],[0,9,10,13,35,41,42,45,200,1300])
    rows=[checks(list(map(F,g)),t) for g in grids for t in (0,1)]
    demo=[symmetric_demo(list(map(F,g)),p) for g,p in
          (([-20,-9,-5,-1,0,1,5,9,20],[2,1,4,1,0,1,4,1,2]),
           ([-9,-8,-3,-1,0,1,3,8,9],[1,1,4,1,5,1,4,1,1]))]
    out=dict(inequalities=rows,symmetric_demos=demo,
             total_checks={k:sum(r[k] for r in rows) for k in ('endpoints','strict_one_defect','exact_triples')})
    s=json.dumps(out,indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-NEAREST-ALTERNATING-TIES-GLOBAL-LIMITS-REPLAY.json').write_text(s)
    print(s,end='')
