#!/usr/bin/env python3
'''Short independent checks of final stabilizer quotient and dimension-six pure-block case. No writes.''' 
import json,sys
from itertools import combinations
from residual_structure import mat_trans,mix,slices,choose_comb,rank,xor_words
from find_rank3_completion import system,solve
from residual_complete_offblock_lifts import D,rank1_4,ab8,to_ab,diagblocks,pi,conjugate,prod,inv,add,bits,binary_span

def main(n='4x4x4_48_201'):
    def rd(q):return json.loads((D/(n+q+'.json')).read_text())
    P=rd('_idempotent_offblock_pencils')
    G=rd('_ambient_residual_symmetry')['ambient_symmetries_and_induced_maps']
    N=slices([v%2 for v in rd('_residual_8cube')['residual']],2)
    W={4:{1,25},7:{8,9,10,26}}
    # The dictionary did not reject any dimension-five projector. Its dimension-six verdicts are logged.
    no={4:set(),7:set()};active=None
    name=D/'residual_light_offblock_pencil_dictionary_201.log'
    for t in name.read_text().splitlines():
        if t.startswith('light '):
            v=t.split();active=int(v[1]),int(v[3]);continue
        if t.startswith('EXACT no span'):
            l,x=active;no[l].add(x)
    assert tuple(map(len,no.values()))==(12,2)
    for light in (4,7):
        S=[]
        for g in G:
            ID=mat_trans([solve(system(g['induced'][2]),1<<j) for j in range(8)])
            if mix(ID,light)==light:S.append(ID)
        O={p['idempotent'] for p in P if p['light']==light}
        norm=lambda x:min(x,x^light)
        assert len(O)==(24 if light==4 else 14) and all(norm(x)==x for x in O)
        print('light',light,'stabilizer',len(S),flush=True)
        seen=set();orbit=[]
        for x in sorted(O):
            if x in seen:continue
            Q={norm(mix(U,x)) for U in S};assert Q<=O;seen|=Q
            orbit.append(Q);print('projector orbit',min(Q),sorted(Q))
        assert set().union(*(q for q in orbit if min(q) in W[light])).isdisjoint(no[light])
        assert set().union(*(q for q in orbit if min(q) in W[light])) | no[light] == O
    Usp=sorted({tuple(sorted(binary_span(U))) for d in range(5) for U in combinations(range(1,16),d) if rank(U)==d},key=lambda t:-len(t))
    def dist(A):
        vals=[mix(mat_trans(A),u) for u in range(16)]
        for U in Usp:
            if ({vals[x] for x in U}&{x^vals[x] for x in U})=={0}:return 4-(len(U).bit_length()-1)
    for id0 in (8,26):
        row=next(o for o in rd('_idempotent_light_7')['idempotent_subspaces'] if o['dimension']==2 and id0==min(x for x in o['masks'] if x not in (0,7)))
        C=[]
        for U in row['eigenspaces']:
            V=[]
            for x in U:
                if rank(V+[x])>len(V):V.append(x)
            assert len(V)==4;C.extend(V)
        T=[conjugate(prod(q,inv(choose_comb(N,7))),C) for q in N]
        P0=next(q['offblock_basis'] for q in P if q['light']==7 and q['idempotent']==id0)
        rankone=set(rank1_4());V=sorted(x for x in binary_span(P0) if x&65535 in rankone and x>>16 in rankone)
        assert len(V)==rank(V)==6
        # No zero-block projected candidate in the pencil; every nonzero one is unique upstairs.
        assert sum(1 for x in binary_span(P0) if x and all(v==0 or v in rankone for v in (x&65535,x>>16)))==6
        L=system(V);T0=[]
        for M in T:
            for j in bits(solve(L,pi(M))):
                x=V[j];a0,b1=to_ab(x&65535);a1,b0=to_ab(x>>16)
                M=add(M,ab8(a0|(a1<<4),b0|(b1<<4)))
            assert not pi(M);T0.append(diagblocks(M))
        E=[[],[]]
        for k in (0,1):
            for q in range(1,256):
                M=[xor_words(T0[j][k][i] for j in bits(q)) for i in range(4)]
                E[k].append((dist(M),q))
        answer=[max(e)[0] for e in E]; witness=[next(q for r,q in e if r==2) for e in E]
        assert answer==[2,2]
        print('pure-block projector',id0,'each diagonal block needs at least two dyads, max distances',answer,'witnesses',witness,flush=True)
if __name__=='__main__':main(*(sys.argv[1:] or []))
