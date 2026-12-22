#!/usr/bin/env python3
"""Exact two-operand multiplication routing and rare-tail bridge replay."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random
from verify_pairwise_rne_iid_linear_precision_bias import tree,half


def prod_checks():
    n=0
    worst=F(0)
    for D in (4,8,16,32,64,128):
        H=2*D*D
        for a in range(D//2+1):
            for b in range(D//2+1):
                W=(H+a)*(H+b)
                q,r=divmod(W,H)
                assert q+int(2*r>H or (2*r==H and q%2))==H+a+b
                assert H*H<=W<2*H*H
                worst=max(worst,F(a*b,H))
                n+=1
    assert worst==F(1,8)
    return dict(exact_input_pairs=n,max_dropped_cross_ulps=str(worst))


def evolve(P,den,N,t):
    assert not N&(N-1)
    for _ in range(N.bit_length()-1):
        Q=Counter()
        for a,u in P.items():
            for b,v in P.items():
                Q[half(a+b,t)]+=u*v
        P=Q
        den*=den
    assert sum(P.values())==den
    return F(sum(p*(x-t)**2 for x,p in P.items()),den)


def exact_laws():
    init=[evolve({0:9,1:6,2:1},16,64,q) for q in (0,1)]
    assert max(init)<F(1,16)
    rows=[]
    for D in (4,8,16,32,64,128):
        one={0:3*(64*D-1),1:64*D-1,D//2:4}
        assert sum(one.values())==256*D
        P=Counter()
        for i,a in one.items():
            for j,b in one.items():
                P[i+j]+=a*b
        den=(256*D)**2
        w=4*D
        v=[evolve(P,den,w,q) for q in (0,1)]
        assert max(v)<F(1,16)
        rows.append(dict(D=D,w=w,even=float(v[0]),odd=float(v[1])))
    return dict(initial_second_moment=[str(x) for x in init],toy_laws=rows)


def bridge():
    rng=Random(513496428)
    B,S=16,32
    N=B*S
    D=N//4
    Kcount=mult=total=sole=prod_double=0
    for j in range(1024):
        A=[rng.randrange(4)==0 for _ in range(N)]
        C=[rng.randrange(4)==0 for _ in range(N)]
        a=[False]*N
        c=[False]*N
        for t in range(j%4):
            a[rng.randrange(N)]=True
        for t in range((j//4)%4):
            c[rng.randrange(N)]=True
        if j%17==0:
            k=rng.randrange(N)
            a[k]=c[k]=True
        prod_double+=sum(x and y for x,y in zip(a,c))
        old=[int(x)+int(y) for x,y in zip(A,C)]
        new=[(D//2 if v else int(x))+(D//2 if z else int(y)) for x,y,v,z in zip(A,C,a,c)]
        L=sum(a)+sum(c)
        for t in (0,1):
            Z=[tree(old[i:i+B],t)-t for i in range(0,N,B)]
            U=[tree(new[i:i+B],t)-t for i in range(0,N,B)]
            l=[sum(a[i:i+B])+sum(c[i:i+B]) for i in range(0,N,B)]
            assert all(0<=y-x<=(F(D,2*B)+2)*r for x,y,r in zip(Z,U,l))
            K=sum(z!=0 for z in Z)
            J=K+L
            v=abs(tree(new,t)-t)
            assert v<=sum(map(abs,Z))*F(1,S)+F(19,16)*J
            if J==1 and L==1:
                assert v==0
                sole+=1
            if K>0: Kcount+=1
            if J>=2: mult+=1
            total+=1
    assert prod_double and sole and Kcount
    return dict(mode_checks=total,singleton_replacement=sole,baseline_defects=Kcount,
                multidefect=mult,same_product_two_flags=prod_double)


if __name__=='__main__':
    C=F(19,16)
    m=F(1,1<<19)
    B=(9+F(9,32))*m+F(9,4)*C*C*(F(1,8)+32*m)**2
    assert B<F(1,16)
    report=dict(product=prod_checks(),exact_laws=exact_laws(),bridge=bridge(),exact_bridge_second_moment_upper=str(B))
    s=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('DENSE-PAIRWISE-RNE-IID-TWO-FACTOR-MATCHED-BIAS-REPLAY.json').write_text(s)
    print(s,end='')
