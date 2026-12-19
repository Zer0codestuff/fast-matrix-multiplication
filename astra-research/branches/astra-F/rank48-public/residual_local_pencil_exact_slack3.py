#!/usr/bin/env python3
'''Complete slack-three pencil test when one heavy syndrome alone leaves at least six singletons necessary.'''
from residual_local_pencil_exact_slack1 import hull,splits
from residual_structure import rank
from find_rank3_completion import system
from itertools import combinations

def test(P,a,b):
    dd=rank(P);assert dd==len(P)
    goal=dd+3;T=hull(P)
    def MR(M):
        x=y=0;z=(1<<b)-1
        while M:
            r=M&z;M>>=b
            if not r or r==x or r==y or r==(x^y):continue
            if not x:x=r
            elif not y:y=r
            else:return 3
        return int(bool(x))+int(bool(y))
    def rem(v,K):
        for k,b in K:
            if v>>k&1:v^=b
        return v
    K=sorted((k,b) for k,(b,w) in system(P).items())[::-1]
    R1=[v for v in T if MR(v)==1];d0=rank(R1)
    assert d0+7<goal
    R1b=sorted((k,b) for k,(b,w) in system(R1).items())[::-1]
    B={}
    for v in T:
        if MR(v)!=2 or not rem(v,R1b):continue
        for x in splits(v,a,b,2):
            s=rem(x,K)
            if s:B.setdefault(s,set()).add(x)
    assert all(rank(R1+list(W))>d0+1 for W in B.values())
    H=sorted(B);B={s:list(V) for s,V in B.items()}
    # Any syndrome not indexed in B has all dyads congruent modulo the rank-one base span.
    singleton={};seen=set();pseen={};tested=[]
    def rep(s):
        if s not in singleton:singleton[s]=next((m for v in T if MR(m:=s^v)==1),None)
        z=singleton[s];return [] if z is None else [z]
    def known(S):return R1+[x for s in S for x in B.get(s,[])]
    def allin(S):return R1+[x for s in S for x in (B[s] if s in B else rep(s))]
    def pf(S):
        V=tuple(sorted(S));assert len(V)==7
        if V in seen:return
        seen.add(V)
        if rank(known(V))+sum(s not in B for s in V)<goal:return
        D0=allin(V)
        if rank(D0)==goal:return D0
    def sides(s):
        if s not in pseen:
            Q=set()
            for v in T:
                x=s^v;r=MR(x)
                if r>2:continue
                assert r>0
                for y in splits(x,a,b,r):
                    q=rem(y,K)
                    if q and q^s:Q.add(min(q,q^s))
            pseen[s]=Q
        return pseen[s]
    for i,j,z in combinations(H,3):
        if i^j==z:continue
        Q=pf(hull((i,j,z))[1:])
        if Q:return 'rankone full',Q
    tested.append(len(seen))
    planes=set()
    for i,j in combinations(H,2):
        S=tuple(sorted((i,j,i^j)))
        if S in planes:continue
        planes.add(S)
        if rank(known(S))+sum(s not in B for s in S)+4<goal:continue
        x=rank(allin(S))
        if x>=dd+2:return 'rankone ≤ goal−1',allin(S)
        if x+4<goal:continue
        assert goal-x>=2
        for h in S:
            for z in sides(h):
                if z in S:continue
                Q=pf(tuple(S)+tuple(z^v for v in (0,*S)))
                if Q:return 'rankone full',Q
    tested.append(len(seen))
    for s in H:
        q=rank(R1+B[s]);need=goal-q
        if need>6:continue
        if need<5:return 'not covered by single-heavy lemma',None
        # With ≥5 outside dyads, two quotient classes must each have both elements present.
        Q0=sides(s);Q=sorted(Q0)
        for x,y in combinations(Q,2):
            if x==y or x^y==s:continue
            if need==6 and min(x^y,x^y^s) not in Q0:continue
            M=pf(hull((s,x,y))[1:])
            if M:return 'rankone full',M
    tested.append(len(seen))
    return 'exact no rankone completion of W plus three directions '+str(tested),None
