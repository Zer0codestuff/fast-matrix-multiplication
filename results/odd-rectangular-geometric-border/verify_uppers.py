#!/usr/bin/env python3
from collections import defaultdict
from fractions import Fraction
from itertools import product
from math import lcm
from pathlib import Path
import json

def verify(n):
    J=json.loads(Path(f'smirnov-{n}.json').read_text())
    assert J['shape']==[2,2,n]
    terms=J['terms'];expected={ (i*2+j,j*n+k,k*2+i) for i,j,k in product(range(2),range(2),range(n))}
    d=1;Br=defaultdict(Fraction);atoms=0
    for T in terms:
        G=[]
        for F in T:
            F=[(int(i),int(e),Fraction(v)) for i,q in F.items() for e,v in q.items()]
            for _,_,v in F:d=lcm(d,v.denominator)
            G.append(F)
        for (i,r,x),(j,s,y),(k,t,z) in product(*G):
            Br[r+s+t,i,j,k]+=x*y*z
            atoms+=1
    lo=min(e for e,i,j,k in Br); hi=max(e for e,i,j,k in Br)
    for e in range(lo,1):
        for i,j,k in product(range(4),range(2*n),range(2*n)):
            assert Br[e,i,j,k]==int(e==0 and (i,j,k) in expected),(n,e,i,j,k)
    assert d=={5:1,7:151200}[n] and len(terms)==3*n+1
    return dict(n=n,slots=len(terms),denominator=d,min_atom_degree=lo,max_atom_degree=hi,brent_positions=16*n*n,expanded_atom_updates=atoms)
if __name__=='__main__':
    print(json.dumps([verify(n) for n in (5,7)],sort_keys=True))
