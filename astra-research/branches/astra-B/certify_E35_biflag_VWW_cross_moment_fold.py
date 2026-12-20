"""Exact cubic cross-arc fold: 6l moment products -> 3l+1 per V vertex."""
from collections import defaultdict
from itertools import product
from fractions import Fraction as F
from pathlib import Path
import json

def add(A,*Q):
    for w,X in Q:
        for i,j,k in product(*X):A[i[0],j[0],k[0]]+=w*i[1]*j[1]*k[1]
def run():
    T=[]
    for l in range(2,17):
        V=list(range(l));A=defaultdict(F);B=defaultdict(F)
        def e(c,i):return [(c*l+i,F(1))]
        def s(c,k):return [(c*l+j,k)for j in V]
        for j in V:
            for a in range(3):
                b,c=(a+1)%3,(a+2)%3
                for d in (0,1):
                    X=[None]*3;X[a]=X[b]=e(d,j);X[c]=[(x,u)for x,u in s(1-d,F(1))if x!=(1-d)*l+j]
                    add(A,(1,X))
            add(A,(l-1,[e(0,j)]*3),(l-1,[e(1,j)]*3))
            X=e(0,j)+s(1,F(1,l));Y=e(1,j)+s(0,F(1,l));Z=e(0,j)+e(1,j)
            add(B,(l,[X]*3),(l,[Y]*3),(-1,[Z]*3))
        add(B,(-F(1,l),[s(0,F(1))+s(1,F(1))]*3))
        C=defaultdict(F)
        for i,j in product(V,repeat=2):
            if i!=j:add(C,(1,[e(0,i)+e(1,j)]*3))
        V0={k:v for k,v in A.items()if v}
        assert V0=={k:v for k,v in B.items()if v}=={k:v for k,v in C.items()if v}
        T.append(dict(l=l,coefficient_entries=len(set(A)|set(B)),old=6*l,shift_fold=3*l+1,pair_fold=l*(l-1),new=min(3*l+1,l*(l-1))))
    J=dict(exact=T,proof='expand the two shifted cubic products; pair-times-total terms have unit weights and remaining global mixed terms are exactly the single cubic of the total; cancellation holds for independent A/B/C variables')
    Path('B-E35-OPPOSITE-BIFLAG-VWW-CROSS-MOMENT-FOLD-EXACT.json').write_text(json.dumps(J,indent=2)+'\n');print(T,flush=True)
if __name__=='__main__':run()
