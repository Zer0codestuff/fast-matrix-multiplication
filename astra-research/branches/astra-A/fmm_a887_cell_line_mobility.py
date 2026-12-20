"""Exact line-closure census for the native and rebased 15-term rational cells."""
from collections import Counter
from itertools import combinations
from fractions import Fraction as Q
import json,math
from pathlib import Path
C=json.load(open('FMM-A884-verify-five-outer-cell-algebras.json'))['results']
B=[r['slots'] for r in C]
A=json.load(open('FMM-A881-disjoint-wide-rational-seed-exchange.json'))
bank=['FMM-A675-native-signed-aligned-full-313-exact.json']+[x['path'] for x in A['seeds']]
def prim(v):
    v=[Q(x)for x in v];m=math.lcm(*(x.denominator for x in v));z=[int(x*m)for x in v]
    g=math.gcd(*z)
    if next(x for x in z if x)<0:g=-g
    return tuple(x//g for x in z)
def lines(T):
    D=[]
    for A in zip(*T):
        G={}
        for i,j in combinations(range(len(A)),2):
            x,y=A[i],A[j];p=next(k for k,v in enumerate(x) if v)
            q=next((k for k in range(len(x)) if x[p]*y[k]-x[k]*y[p]),None)
            if q is None:
                G[i,j]=[z for z,w in enumerate(A) if w==x]
                continue
            d=x[p]*y[q]-x[q]*y[p];V=[]
            for z,w in enumerate(A):
                if z in (i,j):continue
                a=w[p]*y[q]-w[q]*y[p];b=x[p]*w[q]-x[q]*w[p]
                if all(d*t==a*u+b*v for t,u,v in zip(w,x,y)):V.append(z)
            if V:G[i,j]=V
        D.append(G)
    return D
def closure(I,D):
    V=set(I)
    while True:
        W=set(V)
        for G in D:
            for i,j in combinations(sorted(V),2):W.update(G.get((i,j),[]))
        if W==V:return sorted(V)
        V=W
out=[]
for ix,path in enumerate(bank):
    F=json.load(open(path));states=[]
    for h,I in enumerate(B):
        T=[tuple(prim(F[k][i])for k in 'uvw')for i in I]
        R=lines(T)
        V={str(n):[dict(seed=[i,j],closure=C)for i,j in combinations(range(15),2)for C in [closure((i,j),R)]if len(C)==n]for n in range(3,16)}
        S=dict(cell=h,modal_triples=[sum(len(V) for V in G.values())//3 for G in R],
               parallel_counts=[15-len({z[k]for z in T})for k in range(3)],
               pair_point_closure={k:v for k,v in V.items() if v})
        states.append(S)
    print(ix,[(v['modal_triples'],[k for k in v['pair_point_closure']])for v in states],flush=True)
    out.append(dict(path=path,cells=states))
with Path('FMM-A887-cell-line-mobility.json').open('x')as f:
    json.dump(dict(results=out),f,separators=(',',':'));f.write('\n')
