#!/usr/bin/env python3
"""Exact finite guards and physical single-binade control; Gaussian phase law is analytic."""
from fractions import Fraction as F
from collections import Counter
import json, random
from pathlib import Path

def r_odd2(s):
    k,r=divmod(s,2)
    return k+(r and k%2==0)

def r_even2(s):
    k,r=divmod(s,2)
    return k+(r and k%2==1)

def d(x): return max(abs(x)-1,0)

def f8(q): return [0,1,3,7,8][q] if q<=4 else 8*(q-3)

def exact_step(tab,h):
    out=Counter()
    for x,c in tab.items():
        for y,e in tab.items():out[h(x+y)]+=c*e
    return dict(out)

def r_phys_numer(n,p):
    shift=max(n.bit_length()-p,0)
    if shift==0:return n
    q,r=divmod(n,1<<shift)
    half=1<<(shift-1)
    return (q+(r>half or (r==half and q%2)))<<shift

def physical(seed,p,L,w,nrows=96):
    rng=random.Random(seed)
    H=1<<(p-1)
    origin=H+H//2+1
    assert origin%2 and 0<=L<H//2-1
    match=0; C=Counter(); Z=0
    for _ in range(nrows):
        X=[rng.randint(-L,L) for _ in range(w)]
        Y=[origin+x for x in X]
        raw=sum(Y)
        while len(Y)>1:
            X=[r_odd2(X[i]+X[i+1]) for i in range(0,len(X),2)]
            Y=[r_phys_numer(Y[i]+Y[i+1],p) for i in range(0,len(Y),2)]
        assert Y[0]==w*(origin+X[0])
        C[X[0]]+=1
        Z+=r_phys_numer(raw,p)==origin*w
        match+=1
    return dict(p=p, radius=L, width=w, rows=nrows, stages=nrows*(w-1), exact_tree_match=match,
                histogram=dict(sorted(C.items())), correct_terminal_center=Z)

def stochastic_gaps(P):
    K=max(map(abs,P))+3
    return {k:sum(v*((x>=k)-(x<=-k)) for x,v in P.items()) for k in range(-K,K+1)}

def main():
    R=512
    a=b=t=sq=0
    for x in range(0,R+1):
        for y in range(x+1):
            assert d(r_odd2(x+y))+d(r_odd2(x-y))<=d(x)+d(y)-(y>=2)
            a+=1
    for x in range(-R,R+1):
        for y in range(-R,R+1):
            X,Y=d(x),d(y)
            q=d(r_odd2(x+y))
            if X>0 and Y==0:
                assert 2*f8(q)<=f8(X)-1 and 3*q<=2*X
                t+=1
            if X>0 and Y>0:
                assert 2*f8(q)<=f8(X)+f8(Y)+64
                assert q*q<=2*(X*X+Y*Y)
                sq+=1
            assert (r_odd2(x+y)>=1)==(x+y>=1)
            assert (r_odd2(x+y)==0)==(x+y==0)
            b+=1

    U={-1:1,0:1,1:1}; assert exact_step(U,r_odd2)=={-1:3,0:3,1:3}
    mutant=exact_step(U,r_even2)
    assert mutant=={-1:1,0:7,1:1}
    seq=[]
    rng=random.Random(2439)
    for k in range(240):
        # A symmetric finite distribution with one-sided moves, hence P >= P^-.
        P=Counter()
        for x in range(-8,9):
            c=((abs(x)+7)*41+k*29)%17+1
            z=x+rng.randrange(3)
            P[z]+=c
        D=stochastic_gaps(P)
        assert min(D.values())>=0
        A=exact_step(P,r_odd2)
        D2=stochastic_gaps(A)
        rhs=sum((P[y]+P[-y])*D.get(1-y,0) for y in P.keys()|{-z for z in P})
        assert D2[1]==rhs and rhs>=(2*P[0]+P[1]+P[-1])*D[1]
        assert min(D2.values())>=0

    # All probability arithmetic here with exact huge integer counts.
    for sign in (-1,0,1):
        XY={-1:4096-sign,0:4096,1:4096+sign}
        n=[sum(XY.values()),sign]
        for j in range(13):
            A=exact_step(XY,r_odd2)
            den=sum(XY.values()); h=F(XY[0],den); w=F(XY[1]-XY[-1],den)
            den2=sum(A.values())
            assert F(A[1]-A[-1],den2)==(1+h)*w
            assert F(A[0],den2)==h*h+((1-h)**2-w*w)/2
            XY=A
        n+=["%.12f"%float(F(XY[0],sum(XY.values()))),"%.12f"%float(F(XY[1]-XY[-1],sum(XY.values())))]
        seq.append(n)
    out=dict(ternary_stationary={"base":U,"same_tree_next":exact_step(U,r_odd2),"wrong_parity_mutant":mutant},
             symmetry_exact_cases=a,flat_threshold_exact=b,pair_basin_one_defect_exact=t,
             pair_basin_two_defect_exact=sq,reflection_exact_laws=240,three_state_recursion=seq,
             physical=[physical(7217,7,1,256),physical(6471,7,16,32768),physical(9511,9,64,131072,48)],
             scope="Exact pointwise guards, finite correctly normalized single-factor RN words, not Gaussian phase transfer or literature.")
    Path(__file__).with_suffix('.json').write_text(json.dumps(out,indent=2,sort_keys=True)+"\n")
    print(json.dumps(out,sort_keys=True))
if __name__=="__main__":main()
