#!/usr/bin/env python3
"""Exact Laurent upper replays for the full <2,2,t> short-width dossier."""
from collections import defaultdict
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
from primary_bclr import Y5
from primary_corners import X8, X11, rowmap, transpose_factor
from primary_width4 import X13

def swapA(A):
    return {(10*(i//10)+3-i%10,e):v for (i,e),v in A.items()}
def swapB(B):
    return {(10*(3-i//10)+i%10,e):v for (i,e),v in B.items()}
def complementary(X,r):
    return [(rowmap(swapA(A),r),swapB(B),rowmap(C,r))for A,B,C in X]
def collinear(form):
    return {(i,0):w for i,w in form.items()}
def strassen():
    A=[{11:1,22:1},{21:1,22:1},{11:1},{22:1},{11:1,12:1},{21:1,11:-1},{12:1,22:-1}]
    B=[{11:1,22:1},{11:1},{12:1,22:-1},{21:1,11:-1},{22:1},{11:1,12:1},{21:1,22:1}]
    C=[{11:1,22:1},{21:1,22:-1},{12:1,22:1},{11:1,21:1},{11:-1,12:1},{22:1},{11:1}]
    return [tuple(map(collinear,t))for t in zip(A,B,C)]

def check(X,shape,p=None,hole=None):
    m,n,q=shape
    mod=lambda x: (x.numerator*pow(x.denominator,-1,p))%p if p else x
    T=defaultdict(Fraction);count=cntneg=0
    for a,b,c in X:
      assert a and b and c
      for (i,e),(j,f),(k,g) in product(a,b,c):
        d=e+f+g; T[i,j,k,d]+=mod(Fraction(a[i,e])*Fraction(b[j,f])*Fraction(c[k,g]));count+=1;cntneg+=d<0
    M={(10*i+l,10*l+j,10*i+j,0):1 for i in range(1,m+1)for l in range(1,n+1)for j in range(1,q+1)if 10*i+l!=hole}
    got={k:mod(v)for k,v in T.items()if k[-1]<=0 and mod(v)}
    assert got==M,(len(X),shape,p,hole,sorted(set(got)^set(M)))
    return {'products':len(X),'actual_format':shape,'characteristic':p or 0, 'absent_input_position':hole,
            'constant_coefficients':len(M),'raw_contributions':count,'raw_negatives_cancel':cntneg}

def main():
    X4basic=[({(10+l,0):1},{(10*l+j,0):1},{(10+j,0):1}) for l,j in product((1,2),repeat=2)]
    X10=Y5+complementary(Y5,{1:1,2:3})
    X20=X10+[(rowmap(A,{1:4,2:5,3:6}),B,rowmap(C,{1:4,2:5,3:6}))for A,B,C in X10]
    X16=X8+complementary(X8,{1:4,2:5,3:3})
    X11t=[(transpose_factor(A),C,B)for A,B,C in X11]
    X19=X11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1}))for A,B,C in X8]
    X22=X11t+complementary(X11t,{1:1,2:5,3:6,4:7})
    z=json.loads(Path(__file__).with_name('width6-f7.json').read_text());assert z['field']=='F7'
    X19f7=[tuple({(i,e):v for i,e,v in F}for F in t)for t in z['terms']]
    assert len(X19f7)==19
    X11f7=X19f7[:11]
    X22f7=X11f7+complementary(X11f7,{1:1,2:5,3:6,4:7})
    cases=[(X4basic,(1,2,2),None,None),(strassen(),(2,2,2),None,None),
           (Y5,(2,2,2),None,11),(X10,(3,2,2),None,None),
           (X13,(4,2,2),None,None), (X16,(5,2,2),None,None),
           (X19,(6,2,2),None,None),(X22,(7,2,2),None,None),
           (X16,(5,2,2),3,None),(X16,(5,2,2),5,None),
           (X11f7,(4,2,2),7,11),(X19f7,(6,2,2),7,None),(X22f7,(7,2,2),7,None),
           *[(X20,(6,2,2),p,None)for p in (2,3,5)]]
    out=[check(X,d,p,hole=h)for X,d,p,h in cases]
    assert [r['products']for r in out[:8]]==[4,7,5,10,13,16,19,22]
    print(json.dumps(out,indent=2))
if __name__=='__main__':main()
