#!/usr/bin/env python3
"""How far a rank-16 mod-2 residual must move from the rational primitive directions."""
from pathlib import Path
from fractions import Fraction as F
from collections import Counter
import itertools,json,sys
D=Path(__file__).resolve().parent
from fractional_term_graph import primitive
from prepare_fano_coverage import get
from residual_structure import *
def subspaces(L):
    s={frozenset({0})};todo=list(s)
    while todo:
        c=todo.pop()
        for x in L:
            if x not in c:
                q=frozenset(c|{x^y for y in c})
                if q not in s:s.add(q);todo.append(q)
    return list(s)
def basis_of(S):
    U=[]
    for a in sorted(S):
        if len(system(U+[a]))>len(U):U.append(a)
    return U
def compositions(n,k):
    if k==1:
        yield (n,);return
    for i in range(n+1):
        for v in compositions(n-i,k-1):yield (i,*v)
def walsh(v):
    T=list(v);h=1
    while h<len(T):
        for k in range(0,len(T),2*h):
            for i in range(k,k+h):
                a,b=T[i],T[i+h];T[i]=a+b;T[i+h]=a-b
        h*=2
    return T
def exact_cover(scores,r,stop_after_one=False):
    # A full equal-weight tally is a Walsh transform of direction multiplicities.
    # Split the bounded integer slack by weight parity, itself one linear functional.
    n=len(scores);d=n.bit_length()-1;slack=n//2*r-sum(scores)
    if slack<0:return {'r':r,'feasible_count':0,'checked':0}
    count=0;checked=0;witness=None
    for z in range(n):
        seed=[scores[u]+((scores[u]^((z&u).bit_count()%2))&1) for u in range(1,n)]
        rem=n//2*r-sum(seed)
        if rem<0 or rem%2:continue
        for sl in compositions(rem//2,n-1):
            values=[r]+[r-2*(a+2*b) for a,b in zip(seed,sl)]
            v=walsh(values);checked+=1
            if v[0] or any(x<0 or x%n for x in v):continue
            cnt=[x//n for x in v];count+=1
            if witness is None:witness=cnt
            if stop_after_one:return {'r':r,'feasible_count_lower':1,'checked':checked,'witness_multiplicities':witness}
    return {'r':r,'feasible_count':count,'checked':checked,'witness_multiplicities':witness}
if __name__=='__main__':
    out=[]
    for n in ('4x4x4_48_201','4x4x4_48_canonical'):
        X=json.loads((D/(n+'_residual_8cube.json')).read_text());T=[[[F(v) for v in m] for m in r] for r in X['residual_rational_rank16']];P=primitive(T)
        for m in range(3):
            C=[sum((x&1)<<j for j,x in enumerate(r[m])) for p,r in P]
            R=get(n,m);rk=R['rank_each_nonzero_slice'];Q0=[v for v in range(1,256) if all(not (v&w).bit_count()%2 for w in C)]
            X0=subspaces(Q0)
            v=max(((F(sum(rk[x-1] for x in S if x),len(S)//2),tuple(sorted(S))) for S in X0 if len(S)>1))
            blo=list(v[1]);bs=basis_of(blo);S=[xor_words(bs[i] for i in bits(j)) for j in range(len(blo))]
            scores=[0]+[rk[x-1] for x in S[1:]]
            result={'scheme':n,'axis':m,'original_direction_span_rank':rank(C),'sum_of_slice_ranks':sum(scores),'coverage_ratio':str(v[0]),'witness_selector_basis':bs,'witness_slice_ranks_in_basis_order':scores,'cover_tests':[]}
            b=(v[0].numerator+v[0].denominator-1)//v[0].denominator
            for r in range(b,17):
                solve0=exact_cover(scores,r,stop_after_one=r>=16)
                result['cover_tests'].append(solve0)
                if solve0.get('feasible_count',solve0.get('feasible_count_lower')):break
            print(n,m,result,flush=True)
            out.append(result)
    (D/'residual_direction_distance_verified.json').write_text(json.dumps(out,indent=2)+'\n')
