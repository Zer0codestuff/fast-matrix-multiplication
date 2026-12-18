#!/usr/bin/env python3
'''Rank-one defect additions to the old-six diagonal block of the unique (3,3,3) release-six fibre.'''
from residual_local_pencil_exact_slack1 import pencil,test,unfold
from residual_structure import rank,xor_words
from itertools import product,combinations
from collections import Counter
from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent

def main():
    n='4x4x4_48_201';J=json.loads((D/(n+'_frozen_anchor_peeling_upto6.json')).read_text());IX=dict(zip(J['frozen_ids'],J['label_triples']));I=[0,1,2,20,28,42]
    K=[]
    for i in range(3):
        P=[(1<<j)|(1<<k) for j,k in combinations(range(6),2) if IX[I[j]][i]==IX[I[k]][i]]
        assert len(P)==rank(P)==3
        Z=[0]
        for p in P:Z += [x^p for x in Z]
        K.append(Z)
    Q=[(1<<i,1<<i,1<<i) for i in range(6)];C=Counter();out=[]
    def ev(z):return [xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in z) for i,j,k in product(range(6),repeat=3)]
    for u in product(*[Z[1:] for Z in K]):
        M=Q+[u];P,a,b=pencil(*zip(*M));assert rank(P)==6
        v,T=test(P,a,b,6);C[v]+=1
        if T:
            W=unfold(P,T,a,b);assert ev(W)==ev(M);out.append((u,W))
    print('release6 old diagonal plus one defect dyad: exact cases',dict(C),'rank6 fits',len(out),flush=True)
    (D/(n+'_release6_defect_rank1.json')).write_text(json.dumps({'released':I,'defects':K,'counts':dict(C),'rank6_fits':out},separators=(',',':'))+'\n')
if __name__=='__main__':main()
