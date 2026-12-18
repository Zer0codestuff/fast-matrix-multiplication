#!/usr/bin/env python3
'''DPS201 seven-visible case z=3: rank-four joint slice, with three shared dyads.''' 
from residual_release4_six_outer_substitution import prepare,D,span,mul,compatible,ab,add,rank,tensor_basis,transpose,partial_frame,gap1,check,basis
from itertools import product
from collections import Counter
import sys,json

def main(n='4x4x4_48_201'):
    _,I,_,_,_,G=prepare(n);A=sum(G,[])
    UA=tuple(a for a,b,c in A);VB=tuple(b for a,b,c in A)
    D0,D1=[add(ab(*g[0][:2]),ab(*g[1][:2])) for g in G]
    h=Counter();rhist=Counter();sample=[];fail=[];N=0
    P=[]
    for J in product(range(3),repeat=4):
        W=[[t[m] for m,t in zip(J,A) if m==i] for i in range(3)]
        if all(compatible(w) is not None for w in W):P.append((J,W))
    P.sort(key=lambda t:(sum(x==2 for x in t[0]),sum(abs(len(t[1][i])-2) for i in (0,1))))
    def reps(Q,r):
        if r>=2:yield from gap1(Q,3,UA,VB);return
        for T in partial_frame(Q,3,1,UA,VB):yield T
        for T in partial_frame(transpose(Q),3,1,VB,UA):yield tuple((b,a) for a,b in T)
        for T in partial_frame(Q,3,2,UA,VB):
            if rank([b for a,b in T])==2:yield T
    # Because x+y=4 here these four dyads lie in the two original 4D marginal spans.
    for T in tensor_basis(add(D0,D1)):
        for x in range(16):
            Q=D0
            for j,(a,b) in enumerate(T):
                if x>>j&1:Q=add(Q,ab(a,b))
            r=rank(Q);rhist[r]+=1
            if not r or r>3:continue
            for S in reps(Q,r):
                # Relations inside identical outer C labels would reduce the number of visible products.
                words=[sum(v<<(11*i) for i,v in enumerate(ab(a,b))) for a,b in S]
                if rank(words)<3:continue
                V=check(A,T+tuple(S),P);key=x.bit_count(),4-x.bit_count(),3,r
                h[key, bool(V)]+=1;N+=1
                if N%100000==0:print('checked',N,'bad',sum(v for (c,b),v in h.items() if not b),flush=True)
                if V:
                    if h[key,True]<=3:sample.append((key,T,S,V))
                else:
                    if len(fail)<200:fail.append((key,T,S))
                    if len(fail)==1:print('first sticky pattern',key,T,S,flush=True)
    print('seven outer with z3 tested',N,'bad',sum(v for (c,b),v in h.items() if not b),'ranks',sorted(rhist.items()),'hist',sorted(h.items()),flush=True)
    (D/(n+'_release4_seven_outer_z3_substitution.json')).write_text(json.dumps({'released':I,'hist':list(h.items()),'rank_counts':list(rhist.items()),'proof_samples':sample,'unclosed':fail},separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
