#!/usr/bin/env python3
'''Enumerate 13-core projected triples from the known 17 orbit in the hard-five chart; boundary rank screens.'''
from pathlib import Path
from itertools import product
import sys,json,time
from collections import Counter
from residual_structure import rank,xor_words,mix
from find_rank3_completion import system,solve
D=Path(__file__).resolve().parent

def main(n='4x4x4_48_201'):
    def rd(q):return json.loads((D/(n+q+'.json')).read_text())
    J=rd('_release5_hard_embedding');G=J['outer_factors'];IX=J['released'];S=J['slices']
    B=[]
    for i in range(3):
        U=[q[i] for q in G];assert rank(U)==5
        for j in range(8):
            if rank(U+[1<<j])>len(U):U.append(1<<j)
        assert len(U)==11;B.append(system(U))
    def Rebase(q):return tuple(solve(L,x) for L,x in zip(B,q))
    assert [Rebase(q) for q in G]==[(1<<i,1<<i,1<<i) for i in range(5)]
    Z0=rd('_residual_rank17_binary_verified_flip')['masks'];M=rd('_ambient_mode_permutation_transports')['mode_transports']
    P={};K={}
    for h in M:
        for g in h['preserve_frozen_transports']:
            Z=[Rebase([mix(g['induced'][m],z[h['mode_permutation'][m]]) for m in range(3)]) for z in Z0]+[Rebase(q) for q in G]
            Q=[tuple(x>>5 for x in t) for t in Z]
            active=[i for i,t in enumerate(Q) if all(t)]
            if len(active)!=13:continue
            tag=tuple(sorted(Q[i] for i in active))
            K.setdefault(tag,sorted(Z[i] for i in active)+[Z[j] for j in range(len(Z)) if j not in active])
    assert K
    inp=next(iter(K.values()))
    Q0=[xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in inp) for i,j,k in product(range(11),repeat=3)]
    F=[];hist=Counter()
    r1=lambda a,b:sum((b if a>>i&1 else 0)<<(6*i) for i in range(6))
    for X,Z in K.items():
        R0=[xor_words((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in Z) for i,j,k in product(range(11),repeat=3)];assert Q0==R0
        W=[]
        for i in range(3):
            a,b=(i+1)%3,(i+2)%3;V=system([r1(t[a],t[b]) for t in X]);P=[]
            for k in range(5):
                y=0
                for u,v in product(range(6),repeat=2):
                    p=[0,0,0];p[i]=k;p[a]=5+u;p[b]=5+v
                    y|=Q0[(p[0]*11+p[1])*11+p[2]]<<(6*u+v)
                for j,(x,_) in sorted(V.items(),reverse=True):
                    if y>>j&1:y^=x
                P.append(y)
            W.append(rank(P))
        hist[tuple(W)]+=1;F.append({'core_triples':X,'seed22_in_rebase':Z,'frontier_lower':W})
    print('unique projected configurations',len(F),'lower bounds',sorted(hist.items()),flush=True)
    H={'release':IX,'dims':[11,11,11],'tensor':Q0,'configurations':F}
    (D/(n+'_release5_core13_screen.json')).write_text(json.dumps(H,separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
