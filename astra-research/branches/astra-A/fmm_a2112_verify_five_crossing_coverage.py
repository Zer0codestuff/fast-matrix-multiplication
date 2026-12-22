#!/usr/bin/env python3
'''Independent sparse join for support coverage, all packets of sizes≤6.'''
from pathlib import Path
from itertools import combinations
from collections import Counter,defaultdict
import json
from fmm_a2039_KW_rational_conic_reduction import load
from fmm_a2017_KW25_binary_pin_frontier import enc,basis
from fmm_a2018_KW25_binary_full_shell import tensor,compact,test

J=json.load(open('FMM-A2105-quad-crossing-native-five-overcovers.json'));E=json.load(open('FMM-A2052-KW-nonuniform-all-field-flip-certificate-result.json'));K=json.load(open('FMM-A2110-fifth-crossing-supports-result.json'));R=json.load(open('FMM-A2111-fifth-crossing-actual-subtotals-result.json'));p,F=next(load());assert p==J['source']==E['source']==K['source']==R['source'];P=E['packets'];HH={p for p,G in enumerate(P)if len(G)>1};V=set(range(len(P)));
C=[{frozenset(I)for I,L in S}for S in J['C']];natives=defaultdict(list)
for i in V:
    natives[i]=[{S for S in Q if i in S}for Q in C]


def expected(k,I):
    return {tuple(S)for S in I if len(S)==k}


def good(S):
    return bool(S&HH) and all(sum(any(Q<=S for Q in nuts) for nuts in natives[h])>=2 for h in S-HH)


def main():
    # Any width-<=4 ambient requires a physical circuit in each
    # 5-packet set. Independently enlarge only from axis0+axis1 joins.
    raw={4:set(),5:set()}
    for X in C[0]:
        for Y in C[1]:
            U=X|Y
            if len(U)>5:continue
            supp=(U,) if len(U)==5 else (U|{v} for v in V-U)
            if len(U)==4 and any(Z<=U for Z in C[2] if len(Z)<=4):raw[4].add(U)
            for S in supp:
                if any(frozenset(Q) in C[2] for n in (3,4,5) for Q in combinations(S,n)):raw[5].add(S)
    assert not raw[4] and raw[5]=={frozenset(S)for S in J['all_modes']}
    raw3={frozenset(I)for I in combinations(HH,3)}
    raw4={frozenset(I)for I in combinations(HH,4)}
    for h in sorted(V-HH):
        for i,j in [(0,1),(0,2),(1,2)]:
            for X in natives[h][i]:
                for Y in natives[h][j]:
                    U=X|Y
                    if len(U)==4 and good(U):raw4.add(U)
    bigger={6:set(),7:set()}
    for S in raw[5]:
        for v in V-S:
            U=S|{v}
            if all(U-{w} in raw[5] for w in U):bigger[6].add(U)
    for S in bigger[6]:
        for v in V-S:
            U=S|{v}
            if all(U-{w} in bigger[6] for w in U):bigger[7].add(U)
    assert len(bigger[6])==9 and len(bigger[7])==0
    W=raw3|raw4|{S for S in raw[5]|bigger[6]if good(S)}
    assert W=={frozenset(I)for I,M,H in K['supports']}=={frozenset(I)for I,Q,D,r in R['rows']}
    # Independent route for each final local witness, no specialized
    # literal pinning needed: ordinary Koszul directly on full subtotal.
    F0=list(map(enc,F));local=[]
    for I,Q,D,r in R['rows']:
        if Q[0]!='physical pins + exact local lower':continue
        T,a=compact(tensor([F0[j]for i in I for j in P[i]]));z=test(T,a,r)
        print('full native subtotal',I,D,r,z,flush=True)
        local.append((I,D,r,z))
    assert all(w[-1] for w in local)
    out=dict(source=p,exact_supports=sorted(Counter(map(len,W)).items()),axis4set=0,axis5sets=len(raw[5]),axis6sets=len(bigger[6]),axis7sets=len(bigger[7]),locals=local)
    print(out,flush=True)
    Path('FMM-A2112-independent-five-crossing-coverage-result.json').write_text(json.dumps(out)+'\n')

if __name__=='__main__':main()
