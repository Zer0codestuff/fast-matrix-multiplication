#!/usr/bin/env python3
"""Exact logarithmic parameter and ordered tensor-composition fixtures."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product
import json


def ceildiv(a,b):
    return -(-a//b)

def fixed_root(x,p,q):
    N=x**p
    lo,hi=0,1<<ceildiv(N.bit_length(),q)
    while hi-lo>1:
        m=(lo+hi)//2
        if m**q<N: lo=m
        else: hi=m
    assert (hi-1)**q<N<=hi**q
    return hi


def mix_logs():
    # Huge input log dimensions are represented as integers; the N by N
    # arrays themselves are not allocated. All inequalities are exact.
    logs=sorted({10**j+i for j in range(19,91) for i in (-1,0,1,317)} |
                {2**j+i for j in range(64,250,3) for i in (-1,0,1)})
    checks=0
    for X in logs:
        L=(X+1).bit_length()
        dden=fixed_root(X,10,31); gden=fixed_root(X,6,31)
        d=Q(1,dden); g=Q(L,gden)
        y=(d*X+4)/(d+g)
        Y=ceildiv(y.numerator,y.denominator)
        assert 0<Y<X and 0<g<Q(1,10)
        u=(Q(1,2)+g)*Y
        v=(Q(1,2)-d)*(X-Y)
        U=u.numerator//u.denominator
        V=v.numerator//v.denominator
        assert U+V>=ceildiv(X,2)
        Z=fixed_root(X,15,31)*L
        assert dden**3*L**2 <= (8*Z)**2
        assert g*g*Y <= 8*Z
        assert Y**5*((Y+1).bit_length())**14 <= (16*Z)**9
        # Constant shapes/copy slack remains a relative estimate.
        C=2**3000
        for alpha in (Q(1,2),Q(1,2**1000),Q(5,2**8000)):
            I=Q(C,1)/alpha
            P=2**1000
            assert (P/I)/alpha==Q(P,C)
            checks+=1
    assert Q(27,31)*Q(5,9)==Q(15,31)
    assert Q(14,9)-Q(5,9)==1
    assert Q(3,2)*Q(10,31)==Q(15,31)
    assert Q(27,31)-2*Q(6,31)==Q(15,31)
    return {'exact_width_and_cost_ledgers':len(logs),'relative_copy_ledgers':checks}


def f(*terms):
    return dict(terms)

def strassen():
    return [
      (f((0,1),(3,1)), f((0,1),(3,1)), f((0,1),(3,1))),
      (f((2,1),(3,1)), f((0,1)),       f((2,1),(3,-1))),
      (f((0,1)),       f((1,1),(3,-1)),f((1,1),(3,1))),
      (f((3,1)),       f((0,-1),(2,1)),f((0,1),(2,1))),
      (f((0,1),(1,1)), f((3,1)),       f((0,-1),(1,1))),
      (f((0,-1),(2,1)),f((0,1),(1,1)),f((3,1))),
      (f((1,1),(3,-1)),f((2,1),(3,1)),f((0,1))),
    ]

def naive(n,k):
    return [({i*n+j:1},{j*k+h:1},{i*k+h:1})
            for i,j,h in product(range(n),range(n),range(k))]

def kcoord(a,b,wA,nB,wB,crop):
    ia,ja=divmod(a,wA)
    ib,jb=divmod(b,wB)
    i,j=ia*nB+ib,ja*wB+jb
    return None if j>=crop else i*crop+j

def check_kronecker():
    b,kb,crop=5,2,3
    m=2*b
    old=[]
    for TA,TB in product(strassen(),naive(b,kb)):
        new=[]
        for leg,(u,v) in enumerate(zip(TA,TB)):
            wc=(2,b,m) if leg==0 else (2,kb,crop)
            M={}
            for (i,c),(j,d) in product(u.items(),v.items()):
                z=kcoord(i,j,wc[0],b,wc[1],wc[2])
                if z is not None: M[z]=c*d
            new.append(M)
        old.append(new)
    expansion=Counter()
    for U,V,W in old:
        for (a,u),(b,v),(c,w) in product(U.items(),V.items(),W.items()):
            expansion[a,b,c]+=u*v*w
    real=0
    for a,b,c in product(range(m*m),range(m*crop),range(m*crop)):
        ai,aj=divmod(a,m)
        bi,bj=divmod(b,crop)
        ci,cj=divmod(c,crop)
        q=int(ai==ci and aj==bi and bj==cj)
        assert expansion[a,b,c]==q
        real+=q
    # Exact evaluation of every factor-axis application independently
    # from the coefficient check. Tensor of row networks vs separate axes.
    FA=[dd[0] for dd in strassen()]
    FB=[dd[0] for dd in naive(5,2)]
    v=[[((a+1)*(b+7))%13-6 for b in range(25)] for a in range(4)]
    a_stage=[[sum(c*v[j][b] for j,c in a.items()) for b in range(25)] for a in FA]
    for i,j in product(range(len(FA)),range(len(FB))):
        out=sum(c*a_stage[i][b] for b,c in FB[j].items())
        assert out==sum(c*d*v[a][b] for (a,c),(b,d) in product(FA[i].items(),FB[j].items()))
    return {'Brent_positions':m**4*crop**2,'target_nonzeros':real,
            'uncropped_shape':[m,m,4],'cropped_shape':[m,m,crop],
            'axiswise_positions':len(FA)*len(FB),'constructed_slots':len(old)}

if __name__=='__main__':
    print(json.dumps({'asymmetric_budget':mix_logs(),'exact_composition':check_kronecker()},
                     sort_keys=True,indent=2))
