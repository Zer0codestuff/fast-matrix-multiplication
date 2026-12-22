#!/usr/bin/env python3
"""Exact coefficientwise uppers for separated opposite-corner masks, t=2..8."""
from F757_verify_width6_geometric_upper19 import X8,X11,transpose_factor,rowmap
from F770_width6_allchar_BCLR_cross_jet_scout import Y5
from fmm_F815_short_width_crossed_families_exact import reduce
from itertools import product
from pathlib import Path
from collections import defaultdict
from fractions import Fraction
import json

def oriented_leaf(size,p):
    if size==1:return [[{(12,0):1},{(20+j,0):1},{(10+j,0):1}]for j in (1,2)]
    if size==2:return Y5
    if size==3:
        # Primary width3 tape omits A32; send row3 to row1 and swap the contracted coordinate.
        m={1:2,2:3,3:1}
        return [(rowmap({(10*(i//10)+3-i%10,e):x for (i,e),x in A.items()},m),
              {(10*(3-i//10)+i%10,e):x for (i,e),x in B.items()},rowmap(C,m))for A,B,C in X8]
    if size==4 and p==7:
        z=json.loads(Path('../astra-C/C-FMM-994-width6-border19-F7.json').read_text())
        return [tuple({(i,e):v for i,e,v in F} for F in q) for q in z['terms'][:11]]
    if size==4:return [(transpose_factor(A),C,B) for A,B,C in X11]
    raise ValueError(size)

def witness(t,p):
    a=t//2;b=t-a
    X=oriented_leaf(a,p);Y=oriented_leaf(b,p)
    m={i:i+a for i in range(1,b+1)}
    T=X+[(rowmap(C,m),transpose_factor(B),rowmap(A,m))for A,B,C in Y]
    actual=defaultdict(Fraction);rawneg=raw=0
    for A,B,C in T:
        for (i,e),(j,f),(k,g) in product(A,B,C):
            k1=(i,j,k,e+f+g)
            actual[k1]+=reduce(A[i,e]*B[j,f]*C[k,g],p)
            raw+=1;rawneg+=e+f+g<0
    target={(10*w+i,10*i+j,10*w+j,0):1 for w in range(1,t+1)
             for i,j in product((1,2),repeat=2) if (w,i)!=(1,1) and (w,j)!=(a+1,1)}
    got={k:reduce(v,p)for k,v in actual.items()if k[-1]<=0 and reduce(v,p)}
    assert got==target,(t,p,got,target)
    assert len(T)==3*t-2
    print('PASS',t,p,len(T),raw,rawneg,len(target),sum(bool(reduce(v,p))and k[-1]>0 for k,v in actual.items()))

if __name__=='__main__':
    for t in range(2,9):
        for p in (0,2,3,5,7,11):
            if t>=5 and p==2:continue
            if t>=7 and p in (3,5):continue
            witness(t,p)
