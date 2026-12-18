#!/usr/bin/env python3
"""All six-term subsets of the published local rank-50 completion: matroid prefilter and exact obstructions."""
from local_subset_surgery import judge,rank_pivots
from finish_local_subset_surgery import cauchy,exclude_rank_one,rankq
from lift_core import bits
from collections import Counter
from itertools import combinations
from pathlib import Path
import json,random


def candidates(path):
    groups=[set() for a in range(3)]
    for a,b in (map(int,x.split()) for x in open(path)):
        assert 0<=a<3 and 2<=b.bit_count()<=6
        groups[a].add(b)
    P={a|b for a in groups[0] for b in groups[1] if (a|b).bit_count()<=6}
    Q=set()
    for u in P:
        Q.update(u+sum(1<<j for j in c) for c in combinations((j for j in range(50) if not (u>>j&1)),6-u.bit_count()))
    final=[s for s in sorted(Q) if any(s&c==c for c in groups[2])]
    return [tuple(bits(s)) for s in final],len(P),len(Q),[len(g) for g in groups]


def audit(T,S,rng):
    r=len(S)-1
    U=[[T[i][m] for i in S] for m in range(3)]
    for m in range(3):
        c=rank_pivots(U[m],101)
        if len(c)>r:return {'verdict':'full_mode_rank','axis':m,'prime':101,'pivot_columns':c}
    s=judge(T,S,101,rng)
    if s['verdict']=='noncommuting':return s
    piv=[rank_pivots(x,101) for x in U]
    for k in range(3):
        i,j=(k+1)%3,(k+2)%3
        if len(piv[i])!=r or len(piv[j])!=r:continue
        A=[[x[m] for m in piv[i]] for x in U[i]];B=[[x[m] for m in piv[j]] for x in U[j]]
        P=cauchy(A,B,U[k]);
        if not P:return {'verdict':'identically_singular','axes':[i,j,k],'projection':[piv[i],piv[j]]}
    for k in range(3):
        if len(piv[k])!=r:continue
        for p in (3,5,7):
            v=exclude_rank_one(U[k],U[(k+1)%3],U[(k+2)%3],k,p)
            if v:return {'verdict':'rank_one_family_cannot_span',**v}
    return {'verdict':'unresolved','ranks':[rankq(v)[0] for v in U]}


def main():
    T=json.loads(Path('at50_integer_factors.json').read_text())['terms'];R,b,p,n=candidates('at50_ternary_circuits_le6.txt');rng=random.Random(497)
    for m in range(3):
        mp=[[(row[(m+1)%3][i]*row[(m+2)%3][j]) for i in range(16) for j in range(16)] for row in T]
        assert len(rank_pivots(mp,3))==50
    result=[{'ids':S,**audit(T,S,rng)} for S in R];cnt=Counter(x['verdict'] for x in result)
    print(n,b,p,len(R),cnt,flush=True)
    print('unresolved',[x for x in result if x['verdict']=='unresolved'],flush=True)
    Path('at50_all_six_local_judgments.json').write_text(json.dumps({'ternary_circuit_counts':n,'two_mode_dependent_unions':b,'two_mode_six_candidates':p,'three_mode_six_candidates':len(R),'verdict_counts':cnt,'results':result},indent=2)+'\n')
if __name__=='__main__':main()
