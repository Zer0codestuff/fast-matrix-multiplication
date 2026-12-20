#!/usr/bin/env python3
"""The exact 21-term coarse Strassen times generic 2x3 diagonal pencil."""
from pathlib import Path
from fractions import Fraction
from itertools import product
import sys
C=Path(__file__).resolve().parent
sys.path.insert(0,str(C.parent/'ultra4-square-punctured'))
from seed import S,outer,read,coords,MM
N=(8,12,12)
def packet():
    T=[]
    for f,coef in enumerate(((1,0),(0,1),(1,1))):
        for w,a,b,c in S():
            A=tuple(int(w)*t*v for t in coef for v in a)
            B=tuple(int(j==f)*v for j in range(3)for v in b)
            C0=tuple(int(j==f)*v for j in range(3)for v in c)
            T.append((A,B,C0))
    return T
def check(T):
    Z=[0]*(8*12*12);Q=Z.copy()
    for A,B,C0 in T:
        for (i,u),(j,v),(k,w) in product(*[[(i,x)for i,x in enumerate(g)if x]for g in (A,B,C0)]):
            Z[(i*12+j)*12+k]+=u*v*w
    for f in range(3):
        for i,j,k in product(range(2),repeat=3):
            for x in range(2):
                if f!=2 and f!=x:continue
                Q[((x*4+i*2+j)*12+f*4+j*2+k)*12+f*4+k*2+i]=1
    assert Z==Q
def pinned():
    from pathlib import Path
    p=C.parent/'astra-B'/'4x4x4_m48_Q_DPS-pinned-input.txt.gz'
    n,V=read(p);assert n==4 and coords(V,16)==MM(4)
    for a in range(3):
        from sympy import Matrix
        for I in __import__('itertools').combinations(range(48),3):
            if Matrix([V[i][a+1]for i in I]).rank()!=2:continue
            if len({V[i][(a+1)%3+1]for i in I})==3 and len({V[i][(a+2)%3+1]for i in I})==3:
                print(a,I);return a,I
if __name__=='__main__':
    T=packet();check(T)
    if '--pinned' in sys.argv:pinned()
    else:
        print(len(T))
        for t in T:print(*(x for g in t for x in g))
