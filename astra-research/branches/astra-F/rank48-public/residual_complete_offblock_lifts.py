#!/usr/bin/env python3
"""Complete the eight allowed planes for the two exceptional 7-projector cases."""
from residual_light_offblock_pencil import *
from lift_core import bits
from itertools import product,combinations
def read_planes(path):
    D0={};cur=None
    for l in path.read_text().splitlines():
        if l.startswith('light'):
            z=l.split();cur=(int(z[1]),int(z[3]));D0[cur]=[]
        elif l.startswith('syndrome plane '):D0[cur].append(tuple(map(int,l.split()[2:])))
    return D0
def pi(M):
    return sum(((x>>4)&15)<<(4*i) for i,x in enumerate(M[:4])) | (sum((x&15)<<(4*i) for i,x in enumerate(M[4:]))<<16)
def to_ab(x):
    A=sum(bool((x>>(4*i))&15)<<i for i in range(4))
    B=(x>>(4*next(bits(A))))&15
    assert outer4(A,B)==x and A and B
    return A,B
def ab8(a,b):return [b if a>>i&1 else 0 for i in range(8)]
def add(A,B):return [a^b for a,b in zip(A,B)]
def diagblocks(M):
    return [[(v>>(4*m))&15 for v in M[4*m:4*m+4]] for m in range(2)]
def check_mats(X):
    for m in range(2):
        N=[diagblocks(M)[m] for M in X]
        for j,M in enumerate(N):
            d=add(prod(M,M),M)
            if any(d):return ('nonidempotent',m,j,d)
        for i,j in combinations(range(8),2):
            A=add(prod(N[i],N[j]),prod(N[j],N[i]))
            if any(A):return ('noncommuting',m,(i,j),A)
    return ('valid',)
def to_active(S0):
    R=[]
    for m in range(2):
        SS=[diagblocks(M)[m] for M in S0]
        Z=defaultdict(list)
        for x in range(1,16):
            y=[list(evalA(M,x)) for M in SS]
            if any(v!=[0] and v!=[x] for v in y):continue
            u=sum((t==[x])<<i for i,t in enumerate(y));Z[u].append(x)
        A=[];C=[]
        for c,V in sorted(Z.items()):
            for u,tag in system(V).values():A.append(u);C.append(c)
        assert len(A)==4
        B=mat_trans(inv(mat_trans(A)))
        R.extend((a<<(4*m),b<<(4*m),c) for a,b,c in zip(A,B,C))
    return R
def evalA(M,x):return [sum(((m&x).bit_count()%2)<<j for j,m in enumerate(M))]
def main(n):
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    R=read_planes(D/'residual_light_offblock_pencil_syndromes_201.log')
    O=json.loads((D/(n+'_idempotent_light_7.json')).read_text())
    K=json.loads((D/(n+'_idempotent_offblock_pencils.json')).read_text())
    valid=set(rank1_4())
    output=[]
    for id0 in (9,10):
        row=next(q for q in O['idempotent_subspaces'] if q['dimension']==2 and id0==min(x for x in q['masks'] if x not in (0,7)))
        C=[]
        for U in row['eigenspaces']:
            B=[]
            for x in U:
                if rank(B+[x])>len(B):B.append(x)
            assert len(B)==4;C.extend(B)
        S=slices(Q,2);I=slices(Q,2);I=choose_comb(I,7);J=inv(I)
        T=[conjugate(prod(q,J),C) for q in S]
        projected=[pi(q) for q in T]
        W=next(q['offblock_basis'] for q in K if q['light']==7 and q['idempotent']==id0)
        assert binary_span(projected)==binary_span(W)
        for p,U in enumerate(R[7,id0]):
            L=binary_span(W+list(U))
            V=sorted(x for x in L if x and x&65535 in valid and x>>16 in valid)
            assert len(V)==rank(V)==8
            A0=system(V);F0=[solve(A0,u) for u in projected]
            H=[sum(((a>>j)&1)<<i for i,a in enumerate(F0)) for j in range(8)]
            Z=[]
            for x0,c in zip(V,H):
                a0,b1=to_ab(x0&65535);a1,b0=to_ab(x0>>16)
                a=a0|(a1<<4);b=b0|(b1<<4)
                assert pi(ab8(a,b))==x0 and (c&7).bit_count()%2==0
                Z.append((a,b,c))
            S0=[]
            for k,M in enumerate(T):
                for a,b,c in Z:
                    if c>>k&1:M=add(M,ab8(a,b))
                assert not pi(M);S0.append(M)
            proof=check_mats(S0)
            output.append({'light':7,'projector':id0,'plane':p,'unique_inactive_terms_normalized':Z,'witness':proof})
            print('projector',id0,'plane',p,'witness',proof,flush=True)
            if proof[0]=='valid':
                F=to_active(S0)+Z;assert len(F)==16
                # Invert the normalization U^-1 M I^-1 U.
                Cu=mat_trans(C)
                RHS0=prod(mat_trans(I),mat_trans(inv(Cu)))
                RHS=mat_trans(RHS0)
                V=[[xor_words(v for j,v in enumerate(C) if a>>j&1),xor_words(v for j,v in enumerate(RHS) if b>>j&1),c] for a,b,c in F]
                assert [sum((a>>i&1)*(b>>j&1)*(c>>k&1) for a,b,c in V)%2 for i,j,k in product(range(8),repeat=3)]==Q
                print('VERIFIED binary rank16',V,flush=True)
                (D/(n+'_residual_rank16_binary_verified_offblock.json')).write_text(json.dumps({'rank':16,'masks':V},separators=(',',':'))+'\n')
    (D/(n+'_complete_offblock_lifts_7x9_10.json')).write_text(json.dumps(output,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
