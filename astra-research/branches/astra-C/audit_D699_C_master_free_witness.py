"""Independent pure-F2 coefficient audit: arbitrary witnesses, master, gated paths."""
from itertools import product
from random import Random
from collections import Counter

def full(rows):
    out=set()
    for a,b,c in rows.values():
        for z in product(a,b,c):
            if z in out:out.remove(z)
            else:out.add(z)
    return out

def data(F,x,w):
    T={}
    for v,b in enumerate(x):
        M=('m',v);Y=('d',v)
        aa={M}|{('tie',i,v) for i,C in enumerate(F) if any(j==v for j,Z in C)}
        T[M]=[aa,{M}|({Y} if b else set()),{'center'}]
        T['ym',v]=[{M},{Y},{('ym',v)}|({'center'} if b else set())]
    for i,C in enumerate(F):
        for j,(v,pos) in enumerate(C):
            K=('l',i,j);Y=('d',v);r=('row',i);c=('test',i)
            false=(x[v]!=pos); take=bool(w[i]>>j&1)
            T[K]=[{K,('tie',i,v)}|({r} if take else set()),{K,c}|({Y} if false else set()),{'center'}]
            T['yl',i,j]=[{K},{Y},{('yl',i,j)}|({'center'} if false else set())]
            T['xw',i,j]=[{r},{K},{('xw',i,j)}|({'center'} if take else set())]
    return T

def truth(F,x):
    return [sum((x[v]==s)<<j for j,(v,s) in enumerate(C)) for C in F]

def audit(F,n):
    V=tuple(range(n)); reference=None; stats=Counter()
    for x in product((0,1),repeat=n):
        H=truth(F,x)
        choices=[tuple(w for w in range(1<<len(C)) if w.bit_count()%2 and w&H[i]==w) for i,C in enumerate(F)]
        if not all(choices):continue
        for w in product(*choices):
            T=data(F,x,w);A=full(T)
            if reference is None:reference=A
            assert A==reference;stats['valid completions']+=1
            def check(R):
                assert full(R)==A
                assert all(a and b and c for a,b,c in R.values())
                assert len(set(tuple(map(frozenset,u)) for u in R.values()))==len(R)
                stats['exact intermediate']+=1
            def shear(R,one,two,side,other):
                assert R[one][3-side-other]==R[two][3-side-other]
                R[one][side]^=R[two][side]
                R[two][other]^=R[one][other]
                check(R)
            def witness(R,i,p,q):
                assert H[i]>>p&1 and H[i]>>q&1 and p!=q
                X=('l',i,p);Y=('l',i,q);MX=('xw',i,p);MY=('xw',i,q)
                shear(R,X,Y,1,0);shear(R,MX,MY,1,2)
                shear(R,X,MX,0,2)
                shear(R,MX,MY,1,2);shear(R,X,Y,1,0)
            for i,C in enumerate(F):
                for p,q in product(range(len(C)),repeat=2):
                    if p>=q or not (H[i]>>p&1 and H[i]>>q&1):continue
                    R=data(F,x,w)
                    witness(R,i,p,q)
                    ww=list(w);ww[i]^=(1<<p)|(1<<q)
                    assert R==data(F,x,ww)
                    stats['arbitrary witness pair toggles']+=1
            for v in V:
                y=tuple(z^(i==v) for i,z in enumerate(x));HY=truth(F,y)
                if not all(HY):continue
                occ=[(i,j) for i,C in enumerate(F) for j,(vv,s) in enumerate(C) if v==vv]
                assert all(H[i]&HY[i]&~(1<<j) for i,j in occ)
                R=data(F,x,w);nw=list(w)
                for i,j in occ:
                    spare=(H[i]&HY[i]&~(1<<j)); spare=(spare&-spare).bit_length()-1
                    target=1<<spare
                    delta=nw[i]^target
                    todo=[j for j in range(len(F[i])) if delta>>j&1]
                    for p,q in zip(todo[::2],todo[1::2]):witness(R,i,p,q)
                    nw[i]=target
                assert R==data(F,x,nw)
                for i,j in occ:
                    shear(R,('m',v),('l',i,j),0,1)
                    shear(R,('ym',v),('yl',i,j),0,2)
                shear(R,('m',v),('ym',v),1,2)
                for i,j in reversed(occ):
                    shear(R,('ym',v),('yl',i,j),0,2)
                    shear(R,('m',v),('l',i,j),0,1)
                assert R==data(F,y,nw)
                stats['master-bit moves']+=1
    return stats

# Witness-rich widths, gated private circuits, unused and degree-zero controls.
cases=[
(((0,1),(1,1),(2,1),(3,1)),),
(((0,1),(1,0),(2,1)),((0,0),(1,1),(3,1)),((0,1),(2,1),(3,0))),
(((0,1),(1,1),(2,0)),((0,1),(1,0),(2,1)), # gating mode 0 and private check output 2 equals x1
 ((3,1),(4,1),(1,1)),((0,0),(3,0)), # some longer gates and at-most-one m
 ((0,1),(3,1),(4,1),(5,0)),((0,1),(3,1),(4,0),(5,1)))
]
for F,n in zip(cases,(5,4,6)):
    print(len(F),n,dict(audit(F,n)))
