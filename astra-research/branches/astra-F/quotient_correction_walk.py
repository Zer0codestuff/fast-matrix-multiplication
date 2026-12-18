#!/usr/bin/env python3
"""Bounded walk of triples of simple corrections in the full mod-4 tangent quotient."""
from lift_core import *
from find_rank3_completion import system,solve
from mod8_family_obstruction import kernel
from functools import lru_cache
from collections import Counter
from itertools import combinations,product
import heapq,json,random
from sys import argv


def canonical(T):
    z=set()
    for t in T:
        if not all(t):continue
        if t in z:z.remove(t)
        else:z.add(t)
    return tuple(sorted(z))


def mutants(T):
    for i,j in combinations(range(len(T)),2):
        x,y=T[i],T[j]
        for a in range(3):
            if x[a]!=y[a]:continue
            b,c=[m for m in range(3) if m!=a]
            for i1,j1 in ((i,j),(j,i)):
                for r,s in ((b,c),(c,b)):
                    A=list(T[i1]);B=list(T[j1]);A[r]^=B[r];B[s]^=A[s]
                    out=list(T);out[i1]=tuple(A);out[j1]=tuple(B)
                    yield canonical(out)


def dense_score(T):
    # Prefer low Hamming distance in two modes but assign some seats to larger masks.
    if len(T)<3:return -100
    close=[]
    for a,b in combinations(T,2):
        d=sorted((x^y).bit_count() for x,y in zip(a,b));close.append(3*d[0]+2*d[1]+.05*d[2])
    return min(close)+.02*sum(x.bit_count() for u in T for x in u)


def search(depth=9,width=24):
    s,E,T=canonical_library('alphatensor_factorizations_f2.npz');R=residual(E,s,T)
    J=list(jacobian(E,s));Q=BinaryQuotient.build(J,4096,R);js=system(J)
    RNG=random.Random(27451)
    @lru_cache(maxsize=16000)
    def COL(axis,x,y):
        r=[0,0,0];i,j=[a for a in range(3) if a!=axis];r[i]=x;r[j]=y
        C=[]
        for z in range(16):r[axis]=1<<z;C.append(Q.project(rank1(*r,s)))
        return tuple(C)
    def block(t,a):
        b,c=[i for i in range(3) if i!=a];return COL(a,t[b],t[c])
    @lru_cache(maxsize=16000)
    def synd(t):return xor_words(COL(0,t[1],t[2])[i] for i in bits(t[0]))
    def check(T):assert xor_words(synd(t) for t in T)==Q.target
    def solution(L):
        L=canonical(L);assert len(L)<=2;check(L)
        v=solve(js,R^xor_words(rank1(*p,s) for p in L));assert v is not None
        return {'found':True,'terms':L,'basis_corrections':list(bits(v))}
    seeds=[tuple(tuple(t) for t in json.loads(Path('at47_rank3_completion_candidate.json').read_text())['extra'])]
    for A in json.loads(Path('at50_bounded_integer_deformations.json').read_text())['extra_correction_triples']:
        seeds.append(tuple(tuple(t) for t in A))
    seeds=list(dict.fromkeys(canonical(t) for t in seeds))
    for t in seeds:check(t)
    todo=seeds;seen=set(seeds);counters=[];pair_cand=0;direct_counter=0
    for step in range(depth):
        nxt=[]
        for A in todo:
            if len(A)<3:return {**solution(A),'counters':counters}
            # Exhaustively solve any two-factor-frozen pair directly at this node.
            for i,j in combinations(range(3),2):
                for a,b in product(range(3),repeat=2):
                    C=system(block(A[i],a)+block(A[j],b));z=solve(C,Q.target);direct_counter+=1
                    if z is not None:
                        X=list(A[i]);Y=list(A[j]);X[a]=z&65535;Y[b]=z>>16
                        return {**solution((tuple(X),tuple(Y))),'counters':counters,'direct_counter':direct_counter}
            # If one simple summand has zero image, it may be removed.
            for i,t in enumerate(A):
                if not synd(t):return {**solution(A[:i]+A[i+1:]),'counters':counters,'direct_counter':direct_counter}
            new=set(mutants(A))
            for axes in product(range(3),repeat=3):
                C=tuple(x for t,a in zip(A,axes) for x in block(t,a));K=kernel(C)
                probes=list(K)
                if len(K)<=4:
                    probes.extend(xor_words(K[j] for j in bits(u)) for u in range(1,1<<len(K)))
                else:
                    probes.extend(xor_words(K[j] for j in bits(RNG.randrange(1,1<<len(K)))) for _ in range(8))
                for u in probes:
                    H=[list(t) for t in A]
                    for i,a in enumerate(axes):H[i][a]^=(u>>(16*i))&65535
                    new.add(canonical(tuple(map(tuple,H))))
            for H in new:
                if H in seen:continue
                if len(H)<3:return {**solution(H),'counters':counters,'direct_counter':direct_counter}
                seen.add(H);nxt.append((dense_score(H)+RNG.random()*.15,H))
        if not nxt:break
        todo=[H for _,H in heapq.nsmallest(width,nxt)]
        for A in todo:check(A)
        state={'depth':step+1,'new':len(nxt),'total':len(seen),'best_score':min(dense_score(H) for H in todo),'direct_pair_linear_tests':direct_counter};counters.append(state)
        print(state,flush=True)
    return {'found':False,'seeds':len(seeds),'states_generated':len(seen),'direct_pair_linear_tests':direct_counter,'counters':counters}

if __name__=='__main__':
    v=search();Path('at47_rank2_quotient_walk.json').write_text(json.dumps(v,indent=2)+'\n');print({k:w for k,w in v.items() if not isinstance(w,list)},flush=True)
