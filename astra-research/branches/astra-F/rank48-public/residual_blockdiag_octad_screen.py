#!/usr/bin/env python3
"""Exploit 4+4 block diagonal pencil for the large H=14 octad branches."""
from residual_light_slice_idempotents import *
def conjugate(M,A):
    # A and M stored as 8 rows represent an operator; A is columns below.
    B=mat_trans(A);C=inv(B)
    return prod(prod(C,M),B)
def bitset_span(A):
    return sum(1<<x for x in binary_span(A))
def decode(x):
    while x:
        z=x&-x;yield z.bit_length()-1;x^=z
def outer4(a,b):
    return sum(b<<(4*i) for i in range(4) if a>>i&1)
def cartans():
    O=[]
    for A in itertools.combinations(range(1,16),4):
        if rank(A)!=4:continue
        X=inv(mat_trans(A));V=tuple(outer4(a,b) for a,b in zip(A,X))
        O.append((A,V,frozenset(binary_span(V))))
    assert len(O)==840
    return O
def rank1_4():
    return [outer4(a,b) for a,b in itertools.product(range(1,16),repeat=2)]
def main(n):
    D0=json.loads((D/(n+'_residual_8cube.json')).read_text());Q=[x%2 for x in D0['residual']]
    M=json.loads((D/(n+'_idempotent_light_4.json')).read_text())
    S=slices(Q,2);I=choose_comb(S,4)
    T0=[prod(choose_comb(S,x),inv(I)) for x in range(256)]
    G=json.loads((D/(n+'_ambient_residual_symmetry.json')).read_text())['ambient_symmetries_and_induced_maps']
    P={}
    for row in M['idempotent_subspaces']:
        if row['dimension']!=2:continue
        x=min(y for y in row['masks'] if y not in (0,4))
        if all(prod(A,T0[x])==prod(T0[x],A) for A in T0):
            P[x]=row
    assert len(P)==12
    W={}
    for g in G:
        C0=mat_trans(inv(g['induced'][2]))
        phi=lambda x:xor_words(C0[i] for i in range(8) if x>>i&1)
        if phi(4)!=4:continue
        for a in P:W.setdefault(a,set()).add(min(phi(a),phi(a)^4))
    todo=set(P);rep=[]
    while todo:
        a=min(todo);O=W[a]
        assert O<=todo;todo-=O;rep.append((a,len(O)))
    BC=cartans();R1=rank1_4();O=[]
    for a,v in rep:
        K=P[a]['eigenspaces'];C=[]
        for U in K:
            A=[]
            for x in U:
                if rank(A+[x])>len(A):A.append(x)
            assert len(A)==4;C.extend(A)
        Z=[conjugate(x,C) for x in T0]
        S=[]
        for M in Z:
            assert all(not (x&240) for x in M[:4]) and all(not (x&15) for x in M[4:])
            S.append((sum(x<<(4*i) for i,x in enumerate(M[:4])),sum((x>>4)<<(4*i) for i,x in enumerate(M[4:]))))
        W=[[],[]]
        for j in range(2):
            for A,V0,D0 in BC:
                f=sum(1<<u for u in range(256) if S[u][j] in D0)
                W[j].append(f)
        counts=[Counter(x) for x in W];print('projector',a,'orbit',v,'S classes',list(map(len,counts)),flush=True)
        T=[{},{}]
        for j in range(2):
            for k,(A,V0,D0) in enumerate(BC):
                for b in counts[1-j]:
                    Q0=V0+tuple(S[x][j] for x in decode(b));L=set(binary_span(Q0))
                    T[j][k,b]=rank([z for z in R1 if z in L])
        D1=Counter()
        for i,b in enumerate(W[0]):
            for j,c in enumerate(W[1]):
                h=16-(b&c).bit_count().bit_length()+1
                r=T[0][i,c]+T[1][j,b];D1[h,r]+=1
        print('projector',a,'hist (dim H, base0 rank)',D1,flush=True)
        O.append({'projector':a,'orbit_size':v,'penalty':[[list(k),w] for k,w in sorted(D1.items())]})
    (D/(n+'_blockdiag_octad_screen.json')).write_text(json.dumps(O,separators=(',',':'))+'\n')
if __name__=='__main__':main(sys.argv[1] if len(sys.argv)>1 else '4x4x4_48_201')
