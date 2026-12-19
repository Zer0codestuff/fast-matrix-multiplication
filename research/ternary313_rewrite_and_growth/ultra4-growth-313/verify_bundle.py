"""Standalone strict verifier for ternary313-controller.json.gz (standard Python)."""
import gzip,itertools,json,sys
from fractions import Fraction
from pathlib import Path
src=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).with_name('ternary313-controller.json.gz')
d=json.loads(gzip.decompress(src.read_bytes()))
assert d['format']==[7,7,9] and d['rank']==313
U,V,W=[d[k] for k in ('left','right','output')];h=d['child_shift']
assert len(h)==313 and all(type(q)==int and 0<=q<63 for q in h)
for T,n in ((U,49),(V,63),(W,63)):
    assert len(T)==313 and all(len(row)==n and any(row) and all(type(x)==int and abs(x)<=1 for x in row) for row in T)
A=[0]*(49*63*63)
def supp(v):return [(i,x) for i,x in enumerate(v) if x]
factor=[]
for u,v,w in zip(U,V,W):
    l,r,o=map(supp,(u,v,w))
    for (i,p),(j,q),(k,t) in itertools.product(l,r,o):A[(i*63+j)*63+k]+=p*q*t
    factor.append([len(l)*len(r)*abs(z) for z in w])
for i,j,k in itertools.product(range(7),range(7),range(9)):A[((7*i+j)*63+9*j+k)*63+7*k+i]-=1
assert min(A)==max(A)==0
G=range(63)
def add(a,b):return ((a//7+b//7)%9)*7+(a%7+b%7)%7
def sub(a,b):return ((a//7-b//7)%9)*7+(a%7-b%7)%7
def T(d):
    M=[[0]*63 for _ in G]
    for s in G:
        old=add(d,s)
        for t,f in zip(h,factor):M[s][add(t,s)]+=f[old]
    return [[(s,v) for s,v in enumerate(col) if v] for col in zip(*M)]
mat=[T(i) for i in G]
def mul(v,A):return [sum(v[i]*value for i,value in col) for col in A]
one=[1]*63;first=[mul(one,M) for M in mat];second=[mul(first[0],M) for M in mat]
nm,dd=0,1
for d1 in G:
    for d2,M in enumerate(mat):
        three=mul(second[d1],M)
        den=[second[sub(d2,d1)][add(i,d1)] for i in G]
        for x,y in zip(three,den):
            if x*dd>y*nm:nm,dd=x,y
b=Fraction(nm,dd);assert b==Fraction(*d['growth_upper'])
print('313 ternary products; all 194481 coefficient equations correct; 63-state all-depth coefficient growth upper', b)
