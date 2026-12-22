#!/usr/bin/env python3
"""Check depth-three smirnov polar groups and their first effective residue at p=3."""
from contextlib import redirect_stdout
from io import StringIO
from fractions import Fraction
from collections import defaultdict, Counter
from itertools import product
with redirect_stdout(StringIO()):
 import fmm_C992_width6_gauge_invariant_barrier as S
p=3
def vp(x):return S.vp(x,p) if x else 1000
def mon(F,c=1):return {i:v*Fraction(c) for i,v in F.items()}
def add(F,G,s=1):return {i:F.get(i,0)+s*G.get(i,0)for i in F.keys()|G.keys() if F.get(i,0)+s*G.get(i,0)}
def facval(T):return [min(vp(x)for x in F.values())for F in T]
def mod(x):
 x=Fraction(x);assert x.denominator%3
 return x.numerator*pow(x.denominator,-1,3)%3
def scalar(T,s):return (T[0],T[1],mon(T[2],s))
def prim(i):
 T=S.X11[i-1];d=facval(T)
 U=tuple(mon(F,Fraction(3)**(-v))for F,v in zip(T,d))
 return U,-sum(d)
def normalized(i,pa,pb):
 T,h=prim(i);A,B,C=T
 return (mon(A,1/A[pa]),mon(B,1/B[pb]),mon(C,A[pa]*B[pb])),h
def pnormpair(j,k,pa,pb):
 U,h=normalized(j,pa,pb);V,h2=normalized(k,pa,pb);assert h==h2
 V=scalar(V,-1)
 dif=[add(U[i],V[i],-1)for i in range(3)]
 lambdas=[min((vp(v)for v in F.values()),default=1000)for F in dif]
 print("pair",j,k,h,"difference valuations",lambdas)
 D=[mon(F,Fraction(3)**(-(h-1)))for F in dif]
 assert min((vp(x)for F in D for x in F.values()),default=1000)>=0
 return V,D 
def addprod(tab,T,coeff=1):
 for i,j,k in product(*T):
    e=i[-1]+j[-1]+k[-1];loc=(i[0],j[0],k[0],e)
    a=1
    for z,F in zip((i,j,k),T):a*=mod(F[z])
    tab[loc]=(tab[loc]+coeff*a)%3
def deriv(tab,U,D,coeff=1):
 for i in range(3):
    addprod(tab,[D[k]if i==k else U[k]for k in range(3)],coeff)
if __name__=="__main__":
 u,Y=pnormpair(2,4,(12,-2),(41,0))
 v,W=pnormpair(3,8,(13,1),(41,0))
 T=defaultdict(int)
 deriv(T,u,Y);deriv(T,v,W)
 for j in (1,5,7,9,11):addprod(T,prim(j)[0])
 print("remaining δ^-1 nonzero support by t exponent",Counter(i[-1]for i,x in T.items()if x))
 print({i:x for i,x in T.items()if x})
