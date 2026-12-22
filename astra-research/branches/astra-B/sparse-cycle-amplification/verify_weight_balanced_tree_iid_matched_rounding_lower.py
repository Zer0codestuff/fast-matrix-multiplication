#!/usr/bin/env python3
"""Literal irregular-sized integer grids, paths, flags and symbolic constants."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random


def nearest(x,d):
    q,r=divmod(x,d)
    return (q+int(2*r>d or (2*r==d and q%2)))*d


def grid(m):
    return 1<<(m.bit_length()-1)


def shape(n,rng,d=4):
    if n==1:return (n,None,None)
    a=rng.randrange((n+d-1)//d,n-(n+d-1)//d+1)
    return (n,shape(a,rng,d),shape(n-a,rng,d))


def run(T,x,H=None):
    n,A,B=T
    if n==1:return next(x)
    a=run(A,x,H)
    b=run(B,x,H)
    g=grid(n)
    if H is not None:
        pre=n*H+a+b
        assert n<=pre//H<n+1 and grid(pre//H)==g
        assert nearest(pre,g)-n*H==nearest(a+b,g)
    return nearest(a+b,g)


def cut(T,B):
    if T[0]<=B:return [T]
    return cut(T[1],B)+cut(T[2],B)


def top(T,B,q):
    if T[0]<=B:return next(q)
    return nearest(top(T[1],B,q)+top(T[2],B,q),grid(T[0]))


def varying_paths():
    rng=Random(51349671)
    single=physical=multi=0
    erased=0
    for _ in range(512):
        n=rng.randrange(16,256)
        T=shape(n,rng)
        B=rng.randrange(2,n//2)
        pieces=cut(T,B)
        G=grid(n)
        assert all(F(B,4) < z[0] <= B for z in pieces)
        vals=[0]*len(pieces)
        for t in range(12):
            i=rng.randrange(len(pieces))
            a=grid(pieces[i][0])
            r=a*rng.randrange(1,20)
            vals[i]=r
            out=top(T,B,iter(vals))
            assert out<=3*r
            if 2*r<G:
                assert out==0;erased+=1
            single+=1
            vals[i]=0
        xs=[rng.randrange(65) if rng.random()<.04 else 0 for _ in range(n)]
        H=1<<((64*n*(n+64)).bit_length())
        actual=run(T,iter(xs),H)
        sx=[0]
        u=[]
        for z in pieces:
            u.append(run(z,iter(xs[sx[0]:sx[0]+z[0]]),H))
            sx[0]+=z[0]
        assert actual==top(T,B,iter(u))
        J=sum(q!=0 for q in u)
        assert F(actual,G)<=F(sum(u),G)+4*J
        physical+=n-1
        multi+=1
    return dict(single_defect=single,exact_erasure=erased,physical_integer_gates=physical,
                cut_path_ledger=multi)


def laws():
    rng=Random(41348)
    N=64
    D=4
    def calc(T):
        n,L,R=T
        if n==1:
            return Counter({0:127,D:1})
        A=calc(L); B=calc(R)
        out=Counter()
        for a,u in A.items():
            for b,v in B.items():
                out[nearest(a+b,grid(n))]+=u*v
        return out
    stats=[]
    for i in range(20):
        P=calc(shape(N,rng))
        assert sum(P.values())==128**N
        v=F(sum(p*r*r for r,p in P.items()),128**N*grid(N)**2)
        stats.append(float(v))
    return dict(toy_shapes=len(stats),mean_second_moment=sum(stats)/len(stats),
                range_second_moment=[min(stats),max(stats)])


def constants():
    arr=[]
    for l in (F(1,2),F(1,4),F(1,8),F(1,16)):
        C=int(144/l)
        A=C/l
        P=(A.numerator+A.denominator-1)//A.denominator
        beta=2/l
        M=1/(4*beta**2*P**3)
        assert 36/(l*C)<=F(1,4) and beta*beta*P**3*M==F(1,4)
        C2=int(1/l)
        Pbr=16*A*C2/l
        # Pick exact rational stricter than the sqrt(M) condition.
        u=M/(16*beta)
        c=u/(32*A)
        delta=min(M/256,u/Pbr)
        assert 44*delta+4*beta**2*(Pbr*delta+32*A*c)**2<M
        arr.append(dict(balance=str(l),M=str(M),D_ratio_log2_upper=(int(16*C2*A**(1+((M/delta).numerator//(M/delta).denominator).bit_length())/l).bit_length())))
    return arr


if __name__=='__main__':
    data=dict(varying_paths=varying_paths(),small_exact_laws=laws(),constants=constants())
    s=json.dumps(data,indent=2,sort_keys=True)+'\n'
    Path('WEIGHT-BALANCED-TREE-IID-MATCHED-ROUNDING-LOWER-REPLAY.json').write_text(s)
    print(s,end='')
