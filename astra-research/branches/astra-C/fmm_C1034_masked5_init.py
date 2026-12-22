#!/usr/bin/env python3
from pathlib import Path
import sys
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'astra-E'))
from F757_verify_width6_geometric_upper19 import X11
from itertools import product
p=int(sys.argv[1])
ids=([i*10+k for i,k in product(range(1,3),range(1,6)) if (i,k)!=(1,1)],
     [k*10+j for k,j in product(range(1,6),range(1,3))],
     [i*10+j for i,j in product(range(1,3),range(1,3))])
W=([(-2,-2,1,0,0)[a%10-1] for a in ids[0]],
   [(2,2,-1,0,0)[a//10-1]+2*(a%10==2) for a in ids[1]],
   [-2*(a%10==2) for a in ids[2]])
def vec(D,k):
    S=[0]*len(ids[k]); vs=set()
    for (a,e),v in D.items():
        i=ids[k].index(a)
        S[i]=(S[i]+v.numerator*pow(v.denominator,-1,p))%p
        vs.add(e-W[k][i])
    assert len(vs)==1, vs
    return S,vs.pop()
for term in X11:
    A,B,C=[vec(x,k) for k,x in enumerate(term)]
    assert A[1]+B[1]+C[1]==0
    print(*(A[0]+B[0]+C[0]))
for i,j in product((1,2),repeat=2):
    print(*[int(a==i*10+5) for a in ids[0]],
          *[int(a==50+j) for a in ids[1]],*[int(a==i*10+j) for a in ids[2]])
