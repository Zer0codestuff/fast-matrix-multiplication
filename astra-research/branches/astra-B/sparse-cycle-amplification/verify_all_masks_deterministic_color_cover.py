#!/usr/bin/env python3
"""Replay second-moment conditional scores against full exact expectations."""
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import json

from verify_all_masks_succinct_float_apsp_barrier import bucketer


def e_vertices(e):
    return {(0,e[0]),(1,e[1])}


def directional_terms(G,node,coef):
    E=[e_vertices(e) for e in G]
    inc=[i for i,v in enumerate(E) if node in v]
    inc_set=set(inc)
    for i in inc:
        yield E[i],coef[0]
        for j,W in enumerate(E):
            yield E[i]|W,coef[1]
            if j not in inc_set:
                yield E[i]|W,coef[1]


def prospective(G,node,labels,remain,d,coef,log):
    side,v=node
    a,b=d[side],d[1-side]
    individual=[0]*a
    column=[0]*b
    scalar=0
    def allowed(i,j):
        return (i,j) in remain if side==0 else (j,i) in remain
    degree=[sum(allowed(i,j) for j in range(b)) for i in range(a)]
    for V,c in directional_terms(G,node,coef):
        log['streamed_terms']+=1
        left=V-{node}
        fixed=[set(),set()]
        missing=[0,0]
        for v1 in left:
            side1=v1[0]
            if v1 in labels:
                fixed[side1].add(labels[v1])
            else:
                missing[side1]+=1
        if any(len(w)>1 for w in fixed):
            continue
        i=next(iter(fixed[side])) if fixed[side] else None
        j=next(iter(fixed[1-side])) if fixed[1-side] else None
        c/=d[0]**missing[0]*d[1]**missing[1]
        if i is not None:
            individual[i]+=c*(allowed(i,j) if j is not None else degree[i])
        elif j is not None:
            column[j]+=c
        else:
            scalar+=c
    return [individual[i]+scalar*degree[i]+sum(column[j] for j in range(b) if allowed(i,j)) for i in range(a)]


def slow_cond(G,labels,remain,d,coef):
    E=[e_vertices(e) for e in G]
    s=0
    for V,c in ([(v,coef[0]) for v in E]+[(u|v,coef[1]) for u in E for v in E]):
        miss=[0,0]
        for side,i in V:
            miss[side]+=int((side,i) not in labels)
        c/=d[0]**miss[0]*d[1]**miss[1]
        for pair in remain:
            if all(labels.get(v,pair[v[0]])==pair[v[0]] for v in V):
                s+=c
    return s


def one(G,a,b):
    if not a*b<=len(G):
        raise AssertionError
    D=(a,b)
    m=Fraction(len(G),a*b)
    coef=(1/(2*m),-1/(16*m*m))
    N=sorted(set.union(*(e_vertices(e) for e in G)))
    U=set(product(range(a),range(b)))
    initial=len(U)
    log=Counter()
    while U:
        colors={}
        val=slow_cond(G,colors,U,D,coef)
        assert val>=Fraction(len(U),4)
        for node in N:
            scores=prospective(G,node,colors,U,D,coef,log)
            slow=[slow_cond(G,colors|{node:i},U,D,coef) for i in range(D[node[0]])]
            assert all(x-scores[i]==slow[0]-scores[0] for i,x in enumerate(slow))
            i=max(range(len(scores)),key=scores.__getitem__)
            assert slow[i]>=val
            val=slow[i]
            colors[node]=i
            log['exact_conditional_comparisons']+=len(slow)
        new={(colors[(0,i)],colors[(1,j)]) for i,j in G}&U
        assert len(new)>=val
        assert 4*len(new)>=len(U)
        U-=new
        log['colorings']+=1
    return dict(edges=len(G),left=a,right=b,area=initial,**log)


if __name__=="__main__":
    Gs=[
       [(0,j) for j in range(13)],
       [(i,0) for i in range(9)],
       [(i,j) for i in range(4) for j in range(5)],
       [(i,i) for i in range(12)],
       [(i,j) for i in range(8) for j in range(9) if (i*j+3*i+j)%13<5],
       [(0,j) for j in range(8)]+[(i,8) for i in range(1,7)]
    ]
    outputs=[one(*bucketer(G)) for G in Gs]
    out=json.dumps(outputs,sort_keys=True,indent=2)+"\n"
    Path("ALL-MASKS-SUCCINCT-FLOAT-APSP-DETERMINISTIC-COVER-REPLAY.json").write_text(out)
    print(out,end="")
