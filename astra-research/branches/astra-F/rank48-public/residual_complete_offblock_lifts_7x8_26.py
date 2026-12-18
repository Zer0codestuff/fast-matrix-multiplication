#!/usr/bin/env python3
"""The two last light-7 projector classes: local distance and syndrome-bucket tests."""
from residual_complete_offblock_lifts import *
from collections import defaultdict, Counter
def main(n):
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    O=json.loads((D/(n+'_idempotent_light_7.json')).read_text())
    K=json.loads((D/(n+'_idempotent_offblock_pencils.json')).read_text())
    valid=set(rank1_4());ide=set()
    I0={}
    for x in range(65536):
        y=[(x>>(4*k))&15 for k in range(4)]
        if prod(y,y)==y:ide.add(x)
    assert len(ide)==802
    def msk(q):return sum(x<<(4*i) for i,x in enumerate(q))
    out=[]
    for id0 in (8,26):
        row=next(q for q in O['idempotent_subspaces'] if q['dimension']==2 and id0==min(x for x in q['masks'] if x not in (0,7)))
        C=[]
        for U in row['eigenspaces']:
            B=[]
            for x in U:
                if rank(B+[x])>len(B):B.append(x)
            assert len(B)==4;C.extend(B)
        S=slices(Q,2);I=choose_comb(S,7);J=inv(I);T=[conjugate(prod(q,J),C) for q in S]
        W=next(q['offblock_basis'] for q in K if q['light']==7 and q['idempotent']==id0)
        V=sorted(x for x in binary_span(W) if x and x&65535 in valid and x>>16 in valid)
        assert len(V)==rank(V)==6
        L=system(V);F0=[solve(L,pi(u)) for u in T]
        T0=[]
        for k,M in enumerate(T):
            for j in bits(F0[k]):
                x0=V[j];a0,b1=to_ab(x0&65535);a1,b0=to_ab(x0>>16)
                M=add(M,ab8(a0|(a1<<4),b0|(b1<<4)))
            assert not pi(M);T0.append(diagblocks(M))
        bad=[]
        for q in range(1,256):
            c=xor_words(F0[i] for i in bits(q))
            A=tuple(msk([xor_words(T0[j][m][i] for j in bits(q)) for i in range(4)]) for m in range(2))
            if any(x not in ide for x in A):bad.append((q,c,A))
        nb=[];nq=[]
        for u in range(64):
            S=[a for q,c,a in bad if not(c&u)]
            if not S:nb.append(u);nq.append(u);continue
            R=[{a^h for h in ide} for a in S[0]]
            for a in S[1:]:
                R=[{x for x in w if x^v in ide} for v,w in zip(a,R)]
                if not all(R):break
            if all(R):nq.append(u)
        Z=defaultdict(list)
        valid.add(0)
        def rem(v):
            # exact canonical remainder modulo W by a maximal coordinate reduction.
            return min(v^w for w in binary_span(V))
        for x,y in product(valid,repeat=2):
            z=x|(y<<16)
            if z:Z[rem(z)].append(z)
        mx=max(len(s) for q,s in Z.items() if q)
        print('projector',id0,'min removed no translation',min(u.bit_count() for u in nb),
          'min removed with common translation',min(u.bit_count() for u in nq),
          'max nonzero syndrome bucket size',mx,flush=True)
        print('close patterns',[(u,u.bit_count()) for u in nq if u.bit_count()<=3],
              'bucket counts',Counter(len(v) for q,v in Z.items() if q),flush=True)
        out.append({'idempotent':id0,'original_offblock_basis':V,'codes_bad':bad,'no_translation_masks':nb,
                    'common_translation_masks':nq,'nonzero_syndrome_bucket_size_hist':dict(Counter(len(v) for q,v in Z.items() if q)),
                    'minimum_removed_no_translation':min(u.bit_count() for u in nb),'minimum_removed_with_translation':min(u.bit_count() for u in nq),
                    'max_bucket_size':mx})
    (D/(n+'_complete_offblock_lifts_7x8_26.json')).write_text(json.dumps(out,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
