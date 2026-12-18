#!/usr/bin/env python3
"""Independent audit of 1280 matroid union inequalities via coordinate complements."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json

D=Path(__file__).resolve().parent
def vspan(B):
    X={0}
    for v in B:X|={x^v for x in X}
    return X
def bas(V,d):
    B=[]
    for v in V:
        if v not in vspan(B):B.append(v)
    r=len(B)
    for i in range(d):
        if 1<<i not in vspan(B):B.append(1<<i)
    C={}
    for i,A in enumerate(B):
        C[i]=A
    return r,{v: c for c in range(1<<d) for v in [xor([a for i,a in C.items() if c>>i&1])]}
def xor(L):
    x=0
    for v in L:x^=v
    return x
def spaces(d):
    return [sorted(V) for V in sorted({tuple(sorted(vspan(i))) for j in range(d+1) for i in combinations(range(1,1<<d),j)})]
def main():
    name='4x4x4_48_201'
    R=json.loads((D/(name+'_residual_8cube.json')).read_text());ix=[0,1,20,28]
    # Build outside coordinates directly from the ambient integer retraction and frozen factors,
    # then compare inequalities in the resulting independent bases.
    prod4=[R['frozen_tensor_factorization'][R['frozen_ids'].index(z)] for z in ix]
    words=lambda z:sum((int(v)&1)<<j for j,v in enumerate(z))
    E=[]
    for k in range(3):
        U=[words([row[j] for row in R['ambient_integer_embeddings'][k]]) for j in range(8)]
        F=[words(row[k]) for row in prod4];B=U[:]
        for x in F:
            if x not in vspan(B):B.append(x)
        assert len(B)==[11,11,10][k]
        M={xor([b for i,b in enumerate(B) if u>>i&1]):u for u in range(1<<len(B))}
        E.append([M[x]>>8 for x in F])
    E=list(zip(*E));assert all(all(x for x in q) for q in E)
    assert any(all(len(vspan([E[i][m] for i,t in enumerate(J) if t==m])) == 1<<J.count(m) for m in range(3)) for J in product(range(3),repeat=4))
    hist=Counter();margins=Counter();allB=0
    for U,V in product(spaces(3),repeat=2):
        a,u=bas(U,3);b,v=bas(V,3)
        mask=[(i,j,k) for k,i,j in product(range(2),range(3),range(3)) if i>=a or j>=b]
        def p(x,y,z):
            x=u[x];y=v[y]
            return sum(((x>>i&1)&(y>>j&1)&(z>>k&1))<<i0 for i0,(i,j,k) in enumerate(mask))
        Q=xor(p(*t) for t in E)
        S={p(x,y,z) for x,y,z in product(range(8),range(8),range(1,4))}
        if Q==0:dist=0
        elif Q in S:dist=1
        else:
            SS={x^y for x,y in product(S,repeat=2)}
            if Q in SS:dist=2
            elif any(Q^x in SS for x in S):dist=3
            else:
                assert any(Q^x in SS for x in SS);dist=4
        for W in spaces(2):
            c=len(W).bit_length()-1
            old=sum(x not in U or y not in V or z not in W for x,y,z in E)
            margin=a+b+c+old+dist-8
            margins[margin]+=1;hist[dist]+=1;allB+=1
            assert margin>=0
    assert allB==1280
    print('VERIFIED independent 1280 matroid inequalities; exterior coordinates',E,'margin histogram',sorted(margins.items()),'rank-distance counts',sorted(hist.items()))
if __name__=='__main__':main()
