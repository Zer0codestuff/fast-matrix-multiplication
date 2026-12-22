#!/usr/bin/env python3
'''Physical, line-exact small dependencies for rank-one residual packets (A2031).'''
from pathlib import Path
from itertools import combinations
from collections import defaultdict, Counter
import json
from fmm_a2039_KW_rational_conic_reduction import load


def bx(v):return sum(1<<int(i) for i,x in v.items() if int(x)%2)


def joined(vs):
    z=0
    for v in vs:z^=v
    return z


def bitrows(z):
    while z:
        x=z&-z;z^=x;yield x.bit_length()-1


def circuits(L):
    N=len(L); P=defaultdict(list); R={};loc={v:i for i,(p,v) in enumerate(L)};P0=[p for p,v in L];V=[v for p,v in L]
    for i,j in combinations(range(N),2):
        if P0[i]!=P0[j]: P[V[i]^V[j]].append((i,j))
    small=defaultdict(set)
    def record(I):
        p=sum(1<<P0[i] for i in I); small[len(I)].add(I)
        R.setdefault(p,[]).append(tuple((P0[i],V[i]) for i in I))
    for w,Y in P.items():
        if w in loc:
            h=loc[w]
            for i,j in Y:
                if j<h and P0[h] not in (P0[i],P0[j]):record((i,j,h))
        if len(Y)>1:
            for (i,j),(k,l) in combinations(Y,2):
                if j<k and len({P0[i],P0[j],P0[k],P0[l]})==4:record((i,j,k,l))
    for i,j,k in combinations(range(N),3):
        if len({P0[i],P0[j],P0[k]})!=3:continue
        for l,m in P.get(V[i]^V[j]^V[k],()):
            if k<l and len({P0[i],P0[j],P0[k],P0[l],P0[m]})==5:record((i,j,k,l,m))
    assert all(len(set(t))==len(t) for t in R.values())
    print('circuit exact counts',dict(sorted((i,len(z))for i,z in small.items())),dict(sorted(Counter(p.bit_count()for p in R).items())),flush=True)
    return R


def add_size(V,K,lim):
    vv=list(bitrows(K^V));d=lim-V.bit_count()
    for c in combinations(vv,d):yield V | sum(1<<i for i in c)


def make(V,K,R,n):
    # Each candidate 5-set necessarily includes at least one complete
    # circuit in every mode. Enumerate two modes with smallest joint
    # output and then lookup the others by all <=16 nontrivial subsets.
    a,b,c=sorted(range(3),key=lambda k:len(R[k]));C=set()
    for S in R[a]:
        for T in R[b]:
            U=S|T
            if U.bit_count()<=n:C.add(U)
    print('two-mode seed counts',Counter(z.bit_count() for z in C),flush=True)
    Y=set()
    for U in C:
        # Do not generate any arbitrary overcover until the third mode
        # has an actual circuit and coverage needs can still be met.
        for W in R[c]:
            Z=U|W
            if Z.bit_count()==n: Y.add(Z)
            elif Z.bit_count()<n:Y.update(add_size(Z,K,n))
    ans=[]
    for U in Y:
        cover=[0]*3
        S=U
        while S:
            if S.bit_count()>=3:
                for i in range(3):
                    if S in R[i]:cover[i]|=S
            S=(S-1)&U
        if sum(cover)!=2*U and (cover[0]&cover[1] | cover[0]&cover[2] | cover[1]&cover[2])!=U: continue
        if (cover[0]&cover[1] | cover[0]&cover[2] | cover[1]&cover[2])!=U:continue
        ans.append(U)
    print(n,'checked sets',len(Y),'three-mode twice-covered',len(ans),flush=True)
    return sorted(ans)


def main():
    source,F=next(load());cert=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));assert source==cert['source'];R=[];B=[]
    for m in range(3):
        L=[]
        for p,(G,Q) in enumerate(zip(cert['packets'],cert['bases'])):
            H={0}
            for j in Q[m][0]:
                x=bx(F[G[j]][m]);H |= {v^x for v in H}
            assert len(H)==1<<len(Q[m][0]);L.extend((p,v)for v in sorted(H-{0}))
        assert len(set(v for p,v in L))==len(L);print(m,'line count',len(L),flush=True)
        R.append(circuits(L));B.append(L)
    K=(1<<len(cert['packets']))-1
    S=make(B,K,R,5)
    with Path('FMM-A2103-quad-crossing-native-circuits-result.json').open('x') as out:
        json.dump(dict(source=source,C=[[ [list(bitrows(u)),vs] for u,vs in E.items()]for E in R],sets=[list(bitrows(t))for t in S]),out,separators=(',',':'))

if __name__=='__main__':main()
