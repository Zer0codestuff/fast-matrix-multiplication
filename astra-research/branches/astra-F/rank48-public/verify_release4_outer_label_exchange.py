#!/usr/bin/env python3
"""Verify the (x,y,z)↔(y,x,z) isomorphism of outer substitution search predicates."""
from residual_release4_five_outer_substitution import prepare,mul,system,solve,rank,D
import sys,json

def main(n='4x4x4_48_201'):
    _,I,_,ds,_,G=prepare(n);A=sum(G,[])
    P=[3,2,1,0];Out=[]
    for m,d in enumerate(ds):
        U=[1<<i for i in range(8)]
        if m==2:
            a=A[0][m]^A[1][m];b=A[2][m]^A[3][m]
            assert a<256 and b<256 and rank([a,b])==2
            U=[a,b]
            for i in range(8):
                if rank(U+[1<<i])>len(U):U.append(1<<i)
            V=[b,a]+U[2:]
        else:V=U[:]
        for j,q in enumerate(A):
            if rank(U+[q[m]])>len(U):
                U.append(q[m]);V.append(A[P[j]][m])
        assert len(U)==len(V)==rank(U)==rank(V)==d
        L=system(U);W=[mul(V,solve(L,1<<i)) for i in range(d)]
        assert all(mul(W,q[m])==A[P[j]][m] for j,q in enumerate(A))
        assert all(w<256 for w in W[:8])
        if m==2:assert [w>>8 for w in W[8:]]==[2,1]
        Out.append(W)
    print('VERIFIED outer-label exchange preserves all three native spaces and exchanges x/y on the quotient:',I,flush=True)
    (D/(n+'_release4_outer_label_exchange.json')).write_text(json.dumps({'released':I,'permutation_in_group_order':P,'maps':Out},separators=(',',':'))+'\n')
if __name__=='__main__':main(*(sys.argv[1:] or []))
