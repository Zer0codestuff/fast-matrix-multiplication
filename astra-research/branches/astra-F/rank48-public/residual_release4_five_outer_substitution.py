#!/usr/bin/env python3
'''Exhaust five outer-C visible dyads on the DPS201 four-release pencil.''' 
from residual_release4_minimal_outer_substitution import prepare,D,mul,compatible
from find_rank3_completion import system,solve
from itertools import permutations,product,combinations
from collections import Counter
from residual_structure import rank
import sys,json

def ab(a,b):return tuple((a if b>>j&1 else 0) for j in range(11))
def add(a,b):return tuple(x^y for x,y in zip(a,b))
def span(B):
    R=[0]
    for b in B:R += [x^b for x in R]
    return R

def factor(M):
    X=tuple(v for v,_ in system(M).values());r=len(X)
    W=span(X)
    for A in permutations(W[1:],r):
        if rank(A)!=r:continue
        L=system(A);V=[solve(L,c) for c in M]
        yield [(a,sum(((c>>j)&1)<<i for i,c in enumerate(V))) for j,a in enumerate(A)]

def main(n='4x4x4_48_201'):
    R,I,BB,ds,Q,G=prepare(n);A=sum(G,[])
    Z0=tuple(add(ab(*g[0][:2]),ab(*g[1][:2])) for g in G)
    AX=[span([a for a,b,c in g])[1:] for g in G];BY=[span([b for a,b,c in g])[1:] for g in G]
    assert all(rank([a>>8 for a in v])==2 for v in AX) and all(rank([b>>8 for b in v])==2 for v in BY)
    assert rank(AX[0]+AX[1])==rank(BY[0]+BY[1])==4
    policies=[]
    for J in product(range(3),repeat=4):
        X=[[t[m] for m,t in zip(J,A) if m==i] for i in range(3)]
        if all(compatible(v) is not None for v in X):policies.append((J,X))
    hist=Counter();H=[];fail=[]
    def screen(T,code):
        # For scope r<=20, it suffices to kill any four of the five candidate outer products.
        for K in (tuple(range(5)),*combinations(range(5),4)):
            for k in product(range(2),repeat=len(K)):
                U=[[T[i][m] for m,i in zip(k,K) if m==j] for j in range(2)]
                if any(compatible(X) is None for X in U):continue
                for J,X in policies:
                    W=[compatible(U[i]+X[i]) for i in range(2)]+[compatible(X[2])]
                    if any(w is None for w in W):continue
                    f=lambda x,m:(x&255)^mul(W[m],x>>8)
                    assert all(not f(T[i][m],m) for i,m in zip(K,k)) and all(not f(t[m],m) for t,m in zip(A,J))
                    hist[code,len(K)]+=1;H.append((code,T,K,k,J,W));return
        fail.append((code,T));hist[code,0]+=1
    count=0
    for p in (0,1):
        for D0 in {tuple(sorted(v)) for v in factor(Z0[p])}:
            for j,S in enumerate(D0):
                rhs=add(Z0[1-p],ab(*S));assert rank(rhs)==3
                for Ds in {tuple(sorted(v)) for v in factor(rhs)}:
                    count+=1
                    screen([D0[1-j],*Ds,S],(1,3,1) if p==0 else (3,1,1))
    for S in [(a,b) for i in (0,1) for a,b in product(AX[i],BY[1-i])]:
        r0=add(Z0[0],ab(*S));r1=add(Z0[1],ab(*S))
        assert rank(r0)==rank(r1)==2
        for D0,D1 in product({tuple(sorted(v)) for v in factor(r0)},{tuple(sorted(v)) for v in factor(r1)}):
            count+=1;screen([*D0,*D1,S],(2,2,1))
    assert count==2*3*2*28+18*3*3
    print('mixed patterns',count,'histogram maximum projected kills',sorted(hist.items()),'unclosed',len(fail),flush=True)
    (D/(n+'_release4_five_outer_substitution.json')).write_text(json.dumps({'released':I,'witnesses':H,'unclosed':fail},separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
