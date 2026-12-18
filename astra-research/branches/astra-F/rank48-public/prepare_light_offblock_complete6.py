#!/usr/bin/env python3
from residual_complete_offblock_lifts import *
def main(n):
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    O=json.loads((D/(n+'_idempotent_light_7.json')).read_text())
    K=json.loads((D/(n+'_idempotent_offblock_pencils.json')).read_text())
    V=json.loads((D/(n+'_complete_offblock_lifts_7x8_26.json')).read_text())
    for id0 in (8,26):
        row=next(q for q in O['idempotent_subspaces'] if q['dimension']==2 and id0==min(x for x in q['masks'] if x not in (0,7)))
        C=[]
        for U in row['eigenspaces']:
            B=[]
            for x in U:
                if rank(B+[x])>len(B):B.append(x)
            assert len(B)==4;C.extend(B)
        S=slices(Q,2);I=choose_comb(S,7);J=inv(I);T=[conjugate(prod(q,J),C) for q in S]
        projected=[pi(q) for q in T]
        W=next(q['offblock_basis'] for q in K if q['light']==7 and q['idempotent']==id0)
        assert binary_span(projected)==binary_span(W)
        B=next(q for q in V if q['idempotent']==id0)
        X=B['original_offblock_basis'];assert binary_span(X)==binary_span(W)
        a=sum(1<<q for q in B['common_translation_masks'])
        b=sum(1<<q for q in B['no_translation_masks'])
        print(7,id0,len(X),a,b,*X)
        for N in T:
            A,B=diagblocks(N)
            print(pi(N),sum(x<<(4*i) for i,x in enumerate(A)),sum(x<<(4*i) for i,x in enumerate(B)))
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
