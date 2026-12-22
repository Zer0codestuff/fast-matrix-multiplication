#!/usr/bin/env python3
"""Independent all-coefficient F7 repair of F757 by replacing two Smirnov summands."""
import json
from collections import defaultdict
from fractions import Fraction
from itertools import product
import sys
sys.path.insert(0,"../astra-E")
from F757_verify_width6_geometric_upper19 import X8,X11,rowmap,transpose_factor
p=7
def mod(c):
    c=Fraction(c)
    assert c.denominator%p
    return (c.numerator*pow(c.denominator,-1,p))%p
def map_F(F,ex=0,coeff=1):
    return {(i,e+ex):v*coeff for (i,e),v in F.items()}
def sum_F(A,B,sign=1,div=1):
    return {i:(A.get(i,0)+sign*B.get(i,0))/Fraction(div) for i in A.keys()|B.keys()}
def reduce_F(F):
    return {i:mod(v)for i,v in F.items()if mod(v)}
def scale(triple):
    A,B,C=triple
    u=7*B[41,0]
    assert mod(u)
    return (map_F(A,2),map_F(B,0,7/u),map_F(C,2,u))
a1,b1,c1=scale(X11[0]);a2,b2,c2=scale(X11[1])
a,b,c=map(reduce_F,(a1,b1,c1))
da=reduce_F(sum_F(a1,a2,-1,7))
db=reduce_F(sum_F(b1,b2,-1,7))
dc=reduce_F(sum_F(c1,c2,1,7))
assert reduce_F(a2)==a and reduce_F(b2)==b and reduce_F(map_F(c2,0,-1))==c
assert all(e>=0 for F in (a,b,c,da,db,dc)for i,e in F)
print("simple pole established; normalized jets globally coincide modulo 7")
print("Fp7 common A,B,C and tangent dA,dB,dC:",a,b,c,da,db,dc)
D=5
lift=lambda F,G:reduce_F(sum_F(F,map_F(G,D)))
new11=[
    (lift(a,da),lift(b,db),map_F(lift(c,dc),-4-D)),
    (a,b,map_F(c,-4-D,-1)),
]+[tuple(reduce_F(F) for F in T)for T in X11[2:]]

def verify(X,shape,hole=None):
    tab=defaultdict(int);raw=0; rawneg=0
    for A,B,C in X:
        for i,j,k in product(A,B,C):
            e=i[1]+j[1]+k[1]
            tab[i[0],j[0],k[0],e]=(tab[i[0],j[0],k[0],e]+A[i]*B[j]*C[k])%p
            raw+=1;rawneg+=e<0
    got={k:v for k,v in tab.items()if k[-1]<=0 and v}
    m,n,q=shape
    expected={(10*i+l,10*l+j,10*i+j,0):1 for i in range(1,m+1)for l in range(1,n+1)
              for j in range(1,q+1)if 10*i+l!=hole}
    assert got==expected,(len(got),len(expected),{k:v for k,v in got.items()if v!=expected.get(k)})
    print("verified",shape,"hole",hole,"products",len(X),"raw ordered contributions",raw,
          "raw negative occurrences cancel",rawneg,"targets",len(expected),"positive error coefficients",
          sum(bool(v)for k,v in tab.items()if k[-1]>0))
verify(new11,(2,4,2),11)
new11t=[(transpose_factor(A),C,B) for A,B,C in new11]
verify(new11t,(4,2,2),11)
new8=[tuple(reduce_F(F)for F in T)for T in X8]
new19=new11t+[(rowmap(A,{1:5,2:6,3:1}),B,rowmap(C,{1:5,2:6,3:1})) for A,B,C in new8]
verify(new19,(6,2,2))
with open("C-FMM-994-width6-border19-F7.json","w") as f:
    json.dump({"field":"F7","format":[6,2,2],"terms":[
                [[[i,e,v%7]for (i,e),v in sorted(F.items())if v%7] for F in triple] for triple in new19]},f,indent=2)
