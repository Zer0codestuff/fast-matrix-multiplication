#!/usr/bin/env python3
"""Replay for the constant-ratio iid trap amplifier."""
from collections import Counter
from fractions import Fraction as F
import json
from pathlib import Path
from random import Random


def half(x,target=0):
    a,b=divmod(x,2)
    return a+int(b and a%2!=target)


def tree(xs,q=0):
    a=list(xs)
    while len(a)>1:
        a=[half(x+y,q) for x,y in zip(a[::2],a[1::2])]
    return a[0]


def explicit_influence_and_local_checks():
    witness=[]
    for h in range(2,12):
        B=1<<h
        old=[0]+[1]*(B-1)
        new=[2]+[1]*(B-1)
        a,b=tree(old),tree(new)
        assert a==0 and b==2 and b-a-F(2,B)>1
        witness.append(dict(B=B,root_shift=b-a,mean_shift=str(F(2,B))))
    rng=Random(55004834)
    checks=0
    for B in (1,2,4,8,16,32,64):
        for j in range(512):
            old=[rng.randint(-128,128) for _ in range(B)]
            new=old.copy()
            pos=rng.randrange(B)
            change=rng.randrange(192)
            new[pos]+=change
            for q in (0,1):
                diff=tree(new,q)-tree(old,q)
                assert 0<=diff<=F(change,B)+2
                checks+=1
    return dict(local_checks=checks,plus_one_influence_mutants=witness)


def direct_bridge_fixtures():
    rng=Random(4495070)
    B,S=16,32
    N=B*S;D=N//4
    q_modes=(0,1)
    checks=singleton=rare_large=common=0
    for t in range(1200):
        base=[rng.randrange(2) for _ in range(N)]
        if t%5==0:
            # Add rare highly asymmetric, signed-after-shift baselines.
            base[rng.randrange(N)]=rng.randrange(D//2)
        flags=set(rng.randrange(N) for _ in range(t%4))
        changed=[D if i in flags else x for i,x in enumerate(base)]
        L=len(flags)
        for q in q_modes:
            Z=[tree(base[i:i+B],q)-q for i in range(0,N,B)]
            K=sum(z!=0 for z in Z)
            J=K+L
            v=abs(tree(changed,q)-q)
            assert v<=sum(map(abs,Z))*F(1,S)+F(21,16)*J
            if J==0: assert v==0
            elif J==1 and K==0:
                assert v==0
                singleton+=1
            elif J==1 and L==0:
                z=next(z for z in Z if z)
                if abs(z)<S/2:
                    assert v==0
                else:
                    assert v<=3*abs(z)/S
                rare_large+=1
            else:
                common+=1
            checks+=1
    return dict(pairwise_mode_fixtures=checks,singleton_replacement_cases=singleton,
                sole_baseline_cases=rare_large,multidefect_cases=common)


def exact_small_laws():
    out=[]
    for D in (4,8,16,32,64,128):
        N=4*D
        target_means=[]
        M2=[]
        for q in (0,1):
            P={0:32*D-1,1:32*D-1,D:2}
            den=64*D
            for k in range(N.bit_length()-1):
                Q=Counter()
                for a,c in P.items():
                    for b,d in P.items():
                        Q[half(a+b,q)]+=c*d
                P=Q
                den*=den
            assert sum(P.values())==den
            v=F(sum(p*(x-q)**2 for p,x in ((p,x) for x,p in P.items())),den)
            M2.append(float(v))
            target_means.append(float(F(sum(p*x for x,p in P.items()),den)))
            assert v<F(1,16), (D,q,float(v))
        out.append(dict(D=D,width=N,means=target_means,second_moments=M2))
    return out


def constants():
    assert F(23,24)**17<F(1,2)
    assert 256>=15*17
    S=32
    m=F(1,1<<19)
    alpha=F(21,16)
    M=(9+F(9,S))*m+F(9,4)*alpha*alpha*(F(1,8)+S*m)**2
    assert M==F(16668319617,274877906944)<F(1,16)
    assert 10<16 and 5+256==261
    return dict(bridge_second_moment_bound=str(M),display_second_moment=float(M),
                log2_D_growth=261,old_second_moment_threshold=str(F(1,16)),
                new_defect_mean_growth_lower=str(F(1,64)))


if __name__=='__main__':
    report=dict(exact_constants=constants(),local=explicit_influence_and_local_checks(),
                bridge_fixtures=direct_bridge_fixtures(),small_exact_laws=exact_small_laws())
    s=json.dumps(report,indent=2,sort_keys=True)+'\n'
    Path('PAIRWISE-RNE-IID-LINEAR-PRECISION-BIAS-REPLAY.json').write_text(s)
    print(s,end='')
