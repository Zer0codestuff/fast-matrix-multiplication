#!/usr/bin/env python3
"""Cubic degree ledger for independently retained fine half-banks."""
from pathlib import Path
from itertools import product, permutations, combinations
from functools import lru_cache
from collections import Counter
import math,sys,json
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'integral-pan-margin'))
from margin import Tape
from typing import Dict

class Local(Tape):
    def __init__(self,masks):
        # mask tuple per ordinary label, six bits (axis, then fine phase)
        assert len(masks)==3
        self.h=4; self.w=[1]*5+[-1]*5; self.tight=True; self.n=[16]*3
        from margin import bases
        _,e,p=bases(4)
        self.E=[[[{u+8*b:v for u,v in row.items()} for row in e]for b in range(2)]for a in range(3)]
        self.P=[[[{u+8*b:v for u,v in row.items()} for row in p]for b in range(2)]for a in range(3)]
        for a,b in product(range(3),range(2)):
            live={u for i,m in enumerate(masks,1) if m&(1<<(2*a+b))
                  for u in (b*8+i-1,b*8+4+i-1)}
            for A in [self.E,self.P]:
                A[a][b]=[{i:v for i,v in row.items()if i in live}for row in A[a][b]]
    def groups(self):
        D=Counter()
        def add(T):
            for s,U in T:
                if all(U):
                    H=[]
                    for V in U:
                        Q=sorted(V.items());v=Q[0][1]
                        # On ordinary distinct labels, each leg entry is ternary.
                        assert abs(v)==1 and all(abs(x)==1 for _,x in Q)
                        H.append(tuple((k,v*l)for k,l in Q));s*=v
                    D[tuple(H)]+=s
        for sign in product(range(2),repeat=3):
            u=[i+5*s for i,s in enumerate(sign,1)]
            for f in (0,1):
                add(self.symmetric(f,*u));add(self.symmetric(f,u[0],u[2],u[1]))
                for L in permutations(u):add(self.mixed(f,*L))
        self.x.cache_clear();self.y.cache_clear()
        return sum(abs(u)for u in D.values())

UN=(0b010101,0b101010,0b111111)
def C(T):return Local(T).groups()

def approx(c,w):
    # per distinct labels divide permutations of equal mask multiplicities
    return sum(c[m]*math.prod(w[i]for i in m)/math.prod(math.factorial(k)for k in Counter(m).values())for m in c)

if __name__=='__main__':
    P={T:C(T)for T in __import__('itertools').combinations_with_replacement(UN,3)}
    print(json.dumps({str(k):v for k,v in P.items()}))
    w=[]
    for a in range(51):
      for b in range(51-a):
        d={UN[i]:k for i,k in enumerate([a,b,50-a-b])}
        v=(2*(a+b)+4*(50-a-b))**3
        w.append((approx(P,d)/v,d))
    print(sorted(w,key=lambda a:a[0])[:8])
