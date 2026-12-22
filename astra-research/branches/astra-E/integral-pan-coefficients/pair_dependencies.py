#!/usr/bin/env python3
"""Find integral pair dependencies left after aggregation, excluding the unrelated core."""
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'integral-square-next'))
from materialize import *
from odd_family import plan
from collections import defaultdict,deque,Counter
from fractions import Fraction

def family(q,g,swap=True):
    n=2*q+g;h=q+g
    U=next(z for z in load() if z['file']=='derived/section2/2x2x2-r7-derived-e90d233.json')
    z=parse(U);ww=[(q,h)]*3
    shapes=((h,q,q),(h,h,q),(h,h,h),(q,h,h),(q,q,h),(q,q,q),(h,h,h))
    f=[coef(n,tuple(g[j]for g in z),ww,s0)for j,s0 in enumerate(shapes)]
    pp={'widths':ww,'shapes':shapes,'group_shifts':[(0,4,(h,q,q)),(3,1,(q,h,h)),(2,6,(h,h,h))]}
    out=[];counts=[]
    for a,b,o in pp['group_shifts']:
        Z=pair_terms(shapes[a],shapes[b],f[a],f[b],o,flip=(False,)*3)
        if a==2 and swap:
            import materialize
            def assignment_extended(x,y,f,flip=(False,)*3):
                Z=assignment(x,y,f,flip)
                if y==x==(h,h,h) and f==(h,h,h):
                    # Swap high tails q..h-1 with 0..g-1 on the virtual i-axis.
                    b=[v for u,v in Z[0]]
                    for j in range(min(q,g)):b[j],b[q+j]=b[q+j],b[j]
                    Z[0]=[(u,v)for (u,_),v in zip(Z[0],b,strict=True)]
                return Z
            old=materialize.assignment
            materialize.assignment=assignment_extended
            try:Z=pair_terms(shapes[a],shapes[b],f[a],f[b],o)
            finally:materialize.assignment=old
        counts.append(len(Z));out+=Z
    return n,f[5],out,counts

def kernelQ(rows,n):
    piv={}
    for v in rows:
        L={i:Fraction(c)for i,c in v.items()if c}
        while L:
            u=min(L)
            if u not in piv:
                d=L[u];piv[u]={i:c/d for i,c in L.items()};break
            fac=L[u]
            for i,c in piv[u].items():
                q=L.get(i,0)-fac*c
                if q:L[i]=q
                else:L.pop(i,None)
    for k in sorted(set(range(n))-piv.keys()):
        x={k:Fraction(1)}
        for j in sorted(piv,reverse=True):
            v=-sum(a*x.get(i,0)for i,a in piv[j].items()if i!=j)
            if v:x[j]=v
        yield [x.get(i,Fraction(0)) for i in range(n)]
def trim(T,axis):
    m=len(T);X=(axis+1)%3;Y=(axis+2)%3
    E=[[(i,j,v*w)for i,v in t[X].items()for j,w in t[Y].items()]for t in T]
    B=defaultdict(set)
    for k,t in enumerate(E):
        for i,j,z in t:B[i,j].add(k)
    W=set(range(m));queue=deque(next(iter(s))for s in B.values()if len(s)==1)
    while queue:
        k=queue.popleft()
        if k not in W:continue
        W.remove(k)
        for i,j,z in E[k]:
            s=B[i,j];s.remove(k)
            if len(s)==1:queue.append(next(iter(s)))
    remaining=W.copy(); comps=[]
    while remaining:
        Q=[remaining.pop()];c=[]
        while Q:
            k=Q.pop();c.append(k)
            for i,j,z in E[k]:
                for b in B[i,j]&remaining:
                    remaining.remove(b);Q.append(b)
        Xs=sorted({(i,j)for k in c for i,j,z in E[k]})
        EG=[{(i,j):z for i,j,z in E[k]}for k in c]
        comps.append((sorted(c),Xs,EG,c))
    null=[];units=0
    for inds,xs,e,c in comps:
        if len(inds)>160: continue
        R=({i:D[x] for i,D in enumerate(e)if x in D}for x in xs)
        for r in kernelQ(R,len(e)):
            if all(t.denominator==1 for t in r):
                d={i:int(v)for i,v in zip(c,r,strict=True)if v}
                null.append(d);units+=any(abs(v)==1 for v in d.values())
    return dict(axis=axis,remaining=len(W),components=Counter(len(c[0])for c in comps),relations=len(null),unit_pivots=units,
                relations_by_support=Counter(len(d)for d in null)),null
def merge(T):
    Z=fused([(1,z)for z in T])
    return [tuple({i:q*v if a==2 else v for i,v in t0}for a,t0 in enumerate(t))for q,t in Z]
if __name__=='__main__':
    for q,g in [(2,1),(3,1),(4,1),(5,1),(4,2),(5,2),(6,3),(7,3)]:
        n,core,T,C=family(q,g)
        V=merge(T);print('n,q,g,C,r,merge',n,q,g,C,len(T),len(V),flush=True)
        for a in range(3):
            s,N=trim(V,a);print(s,flush=True)
            if N:(HERE/f'pairs-q{q}-g{g}-axis{a}.json').write_text(json.dumps(dict(metadata=s,relations=N)))
