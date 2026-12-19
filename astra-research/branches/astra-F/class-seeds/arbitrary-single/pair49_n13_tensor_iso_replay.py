#!/usr/bin/env python3
"""Verify the stored local iso witnesses directly in all tensor coefficients."""
from pair49_shrink import *

def inverse(R):
    n=len(R);U=[u|(1<<(n+i)) for i,u in enumerate(R)]
    for j in range(n):
        k=next(k for k in range(j,n) if U[k]>>j&1);U[j],U[k]=U[k],U[j]
        for k in range(n):
            if k!=j and U[k]>>j&1:U[k]^=U[j]
    assert [u&((1<<n)-1) for u in U]==[1<<i for i in range(n)]
    return [u>>n for u in U]

def transpose(R):
    n=len(R)
    return [sum(((R[j]>>i)&1)<<j for j in range(n)) for i in range(n)]

def fct(R,x):
    return sum(((z&x).bit_count()%2)<<j for j,z in enumerate(R))

def change(d,e,k):
    A=k['matrix_isotopy']['left']
    D=transpose(inverse(k['matrix_isotopy']['right_inverse']))
    S=k['source_basis'];T=k['target_basis'];n=len(S)
    source_col=transpose(S)
    coefs=[fct(inverse(source_col),1<<j) for j in range(n)]
    J=[xor_words(T[q] for q in bits(u)) for u in coefs]
    third=transpose(inverse(transpose(J)))
    p=k['modes'];m=k['slice_mode'];a,b=(m+1)%3,(m+2)%3
    F0={a:A,b:D,m:third}
    assert [len(F0[j]) for j in range(3)]==d['rank_type']
    assert all(len(system_cols(F0[j]))==d['rank_type'][j]==e['rank_type'][p[j]] for j in range(3))
    def move(t):
        v=[0]*3
        for j,x in enumerate(t):v[p[j]]=fct(F0[j],x)
        return tuple(v)
    U=list(map(move,d['terms']));R=e['rank_type']
    x=xor_words(rank1(*u,R) for u in U);z=xor_words(rank1(*u,R) for u in e['terms'])
    assert x==z and x
    return [F0[j] for j in range(3)],p

if __name__=='__main__':
    A=json.loads((H/'pair49_deep_removals_classified_n13_unpeeled.json').read_text())
    F=[json.loads(l) for l in (H/'pair49_n13_tensor_isomorphisms.jsonl').read_text().splitlines()]
    O=[]
    for r in F:
        if not r['certificate']:continue
        i,j=r['source'],r['target'];m,p=change(A[i],A[j],r['certificate'])
        print(i,j,A[i]['rank_type'],A[j]['rank_type'],p,flush=True)
        O.append({'source':i,'target':j,'matrices_row_masks':m,'mode_permutation':p,'verified_all_coefficients':True})
    assert len(O)==2
    (H/'pair49_n13_tensor_iso_replay.json').write_text(json.dumps(O,separators=(',',':'))+chr(10))
