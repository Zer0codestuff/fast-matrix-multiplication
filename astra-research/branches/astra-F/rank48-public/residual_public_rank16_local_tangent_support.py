#!/usr/bin/env python3
'''Enumerate all rational tangent directions with maximal fixed-term support.'''
from pathlib import Path
from fractions import Fraction as Q
from itertools import product
import sys,json
D=Path(__file__).resolve().parent

def basis(L,X):
    B={i:row for i,row in L}
    for r in X:
        r=list(r)
        for i,b in sorted(B.items()):
            v=r[i]
            if v:r=[x-v*y for x,y in zip(r,b)]
        if not any(r):continue
        i=next(i for i,x in enumerate(r) if x);v=r[i];r=tuple(x/v for x in r)
        for j,b in list(B.items()):
            if b[i]:B[j]=tuple(x-b[i]*y for x,y in zip(b,r))
        B[i]=r
        if len(B)==4:return tuple(sorted(B.items()))
    return tuple(sorted(B.items()))

def vectors(B):
    K={i for i,r in B}
    for i in range(4):
        if i not in K:
            v=[Q(0)]*4;v[i]=Q(1)
            for k,r in B:v[k]=-r[i]
            yield tuple(v)

def main():
    J=json.loads((D/'public_rank16_rational_exact_tangents.json').read_text());out=[]
    for S in J:
        V=[[Q(x) for x in r] for r in S['exact_tangents']];B0=[[] for i in range(16)]
        for k,(i,j,l) in enumerate(S['coordinates']):B0[i].append(tuple(v[k] for v in V))
        B0=[basis((),r) for r in B0];best=0;H=set();visited=set()
        def go(i,L,F):
            nonlocal best,H
            if len(L)==4 or len(F)+16-i<best:return
            if i==16:
                if len(F)>best:best=len(F);H=set()
                if len(F)==best:H.add((F,L))
                return
            k=(i,L,F)
            if k in visited:return
            visited.add(k)
            T=basis(L,[x for i,x in B0[i]]);go(i+1,T,F+(i,));go(i+1,L,F)
        go(0,(),());Q0=[]
        for F,L in sorted(H):
            z=[i for i in range(16) if i not in F];V0=[list(map(str,v)) for v in vectors(L)]
            dims=[basis((),[])] if False else []
            print(S['name'],'fixed',len(F),'support',z,'parameter subspace',V0,flush=True)
            Q0.append({'changed_terms':z,'parameters':V0})
        out.append({'name':S['name'],'fixed_max':best,'spaces':Q0})
    (D/'public_rank16_rational_local_tangent_support.json').write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main()
