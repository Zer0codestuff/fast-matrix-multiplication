#!/usr/bin/env python3
'''Independent three-mode join after sorted C++ six-relation census.'''
from pathlib import Path
from itertools import combinations
from collections import Counter
import json
from fmm_a2103_quad_crossing_native_circuits import bitrows

J=json.load(open('FMM-A2105-quad-crossing-native-five-overcovers.json'));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=json.load(open('FMM-A2114-six-crossings-circuits-and-supports-result.json'));R=json.load(open('FMM-A2115-six-crossing-actual-subtotals-result.json'));assert J['source']==E['source']==K['source']==R['source'];P=E['packets'];HH={p for p,G in enumerate(P)if len(G)>1};B=(1<<len(P))-1

def mask(xs):return sum(1<<j for j in xs)

def below(U):
    V=U
    while V:
        if V.bit_count()>=3:yield V
        V=(V-1)&U

def enlarge(U,B,k):
    for X in combinations(list(bitrows(B&~U)),k-U.bit_count()):yield U|mask(X)


def main():
    C=[{mask(I)for I,L in S}for S in J['C']];D=[set()for i in range(3)]
    for line in Path('FMM-A2116-six-native-relations-sorted.txt').read_text().splitlines():
        h,*U=map(int,line.split());D[h].add(mask(U))
    assert [len(S)for S in D]==[10566]*3;M=[a|b for a,b in zip(C,D)];S6=set()
    for U in set.union(*D):
        T=set(below(U))
        if all(T&Q for Q in M):S6.add(U)
    Q={A|B0 for A in C[0]for B0 in C[1] if (A|B0).bit_count()<=6};X=set()
    for U in Q:
        for V in C[2]:
            W=U|V;c=W.bit_count()
            if c==6:X.add(W)
            elif c<6:X.update(enlarge(W,B,6))
    S6|=X
    assert S6=={mask(I)for I in K['overcovers']['6']}
    S7=set()
    for U in S6:
        for j in bitrows(B&~U):
            V=U|(1<<j)
            if all(V^(1<<h)in S6 for h in bitrows(U)):S7.add(V)
    assert S7=={mask(I)for I in K['overcovers']['7']}
    assert not any(all(W^(1<<h)in S7 for h in bitrows(U))for U in S7 for j in bitrows(B&~U) if (W:=U|(1<<j)))
    def no_peel(U):
        cs=[0]*3
        for T in below(U):
            for i in range(3):
                if T in M[i]:cs[i]|=T
        free=[j for j in bitrows(U) if j not in HH and sum(S>>j&1 for S in cs)<2]
        if free:return False
        return U&mask(HH) or U.bit_count()>6
    small={3:set(),4:set(),5:set()}
    for k in (3,4,5):
        # Distinct sparse witness method: for each possible anchor
        # singleton choose an incident circuit in each of two modes,
        # generate supersets, also enumerate all nonsingleton subsets.
        seeds={mask(I)for I in combinations(sorted(HH),k)}
        for a,b in [(0,1),(0,2),(1,2)]:
            for X in C[a]:
                if X.bit_count()>k:continue
                for Y in C[b]:
                    if X&Y&~mask(HH)==0:continue
                    W=X|Y
                    if W.bit_count()<=k:seeds.update(enlarge(W,B,k))
        small[k]={U for U in seeds if no_peel(U)}
    f=set.union(*small.values(),{U for U in S6|S7 if no_peel(U)})
    assert f=={mask(I)for I in K['supports']}=={mask(I)for I,Q,D0,r in R['rows']}
    C0=dict(source=J['source'],six_circuits=[len(x)for x in D],overcovers=[len(S6),len(S7),0],verified_supports=sorted(Counter(U.bit_count()for U in f).items()))
    print(C0,flush=True)
    Path('FMM-A2117-independent-six-overcover-join-result.json').write_text(json.dumps(C0)+'\n')

if __name__=='__main__':main()
