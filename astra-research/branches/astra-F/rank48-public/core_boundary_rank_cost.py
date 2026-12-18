#!/usr/bin/env python3
"""Exact low-rank cross-boundary repair cost in the 14-product projected-core quotient."""
from pathlib import Path
import sys,json
import itertools
from collections import Counter
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D.parent))
from lift_core import *
def w(f):return sum((v&1)<<j for j,v in enumerate(f))
def mat(a,b):return sum(b<<(8*j) for j in bits(a))
def search(C,R,m):
    J=[mat(w(t[1-m]),w(t[2])) for t in C];Q=BinaryQuotient.build(J,48,0)
    target=[sum((R[64*(a if m==0 else b+2)+8*(a if m==1 else b+2)+c]&1)<<(8*b+c) for b in range(6) for c in range(8)) for a in range(2)]
    X=[Q.project(v) for v in target];assert X[0] and X[1] and X[0]!=X[1]
    S={}
    for a,b in itertools.product(range(1,64),range(1,256)):
        S.setdefault(Q.project(mat(a,b)),(a,b))
    S.pop(0,None)
    U=tuple(X)+(X[0]^X[1],)
    pairs=[]
    for s in U:
        Xs=[(a,a^s) for a in S if a^s in S]
        pairs.append(Xs)
    # Any rank less than two would have top-mode rank <2.
    for i,j in itertools.combinations(range(3),2):
        a,b=U[i],U[j]
        if a in S and b in S:
            return 2,{'target_syndromes':list(map(hex,U)),'example_columns':[S[a],S[b]]}
    for i in range(3):
        for j in range(3):
            if i==j:continue
            if pairs[i] and U[j] in S:
                a,b=pairs[i][0]
                return 3,{'type':'2+1','example_columns':[S[a],S[b],S[U[j]]]}
    for c in S:
        a,b=c^U[0],c^U[1]
        if a in S and b in S:return 3,{'type':'1+1+1','example_columns':[S[a],S[b],S[c]]}
    for i,j in itertools.combinations(range(3),2):
        if pairs[i] and pairs[j]:
            A,B=pairs[i][0],pairs[j][0]
            return 4,{'type':'2+2','example_columns':[S[q] for q in A+B]}
    return 'at-least-4',{'rank1_quotient_size':len(S),'rank1_hits_among_three_nonzero_target_combinations':sum(x in S for x in U),
                          'rank2_pair_counts':list(map(len,pairs))}
if __name__=='__main__':
    for name in ('4x4x4_48_201','4x4x4_48_canonical'):
        C=json.loads((D/(name+'_core_boundary.json')).read_text())['core_terms']
        R=json.loads((D/(name+'_residual_8cube.json')).read_text())['residual']
        out=[search(C,R,m) for m in range(2)]
        print(name,out)
        (D/(name+'_individual_boundary_cost.json')).write_text(json.dumps(out,indent=2)+'\n')
