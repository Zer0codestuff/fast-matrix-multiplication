"""Finite six-simple-pole cases in the fixed rational Cartan template."""
import argparse,json
from functools import reduce
from itertools import product,permutations
from operator import xor
from pathlib import Path
from collections import Counter
from fmm_binary_cyclic_diagonal_template import independent_basis,diag_pack,quad,map_rank,rankrows,bits
from fmm_binary_cyclic_four_coalescent import BIL,linear,signature
from fmm_binary_cyclic_residual_cubes import pack,cyc,transpose
from fmm_binary_cyclic_one_orbit_pole import outer
from fmm_binary_cyclic_five_mixed_transverse import contr,alt_lookup,decompose

def image_basis(L):
    P=[]
    for a in L:
        if rankrows(P+[a])>len(P):P.append(a)
    return P

def inv(M):
    n=len(M);L=list(M)
    X=[1<<i for i in range(n)]
    for j in range(n):
        k=next(i for i in range(j,n) if L[i]>>j&1)
        L[j],L[k]=L[k],L[j];X[j],X[k]=X[k],X[j]
        for k in range(n):
            if k!=j and L[k]>>j&1:L[k]^=L[j];X[k]^=X[j]
    return X

def ctor():
    Q=json.loads(Path('C-FMM-108-F2-fixed-Cartan-diagonal-ranks.json').read_text())
    B=[]
    for r in Q['template']:
        B.append({diag_pack([quad(*v,f) for f in range(9)]):v for v in independent_basis(r['basis'])})
    F0=diag_pack([(0 if i==j else 1<<(3*j+i)) for i,j in product(range(3),repeat=2)])
    T0=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
    return B,F0,T0
def oriented(T,H):
    for o in product((False,True),repeat=4):
        Z=[(x,z,y) if q else (x,y,z) for (x,y,z),q in zip(H,o)]
        yield o,T^reduce(xor,(cyc(*u) for u in Z),0)

def mixed():
    B,F0,T0=ctor();C=Counter();out=[]
    for Z in product(*B):
        S=F0^reduce(xor,Z)
        if map_rank(S,3)>2:continue
        C['diagonal_profiles_rankle2']+=1
        H=[B[i][z] for i,z in enumerate(Z)]
        for p,(x,y,z) in enumerate(H):
            for a,b,w in permutations((x,y,z)):
                if not BIL(a,b):continue
                V=decompose(S^outer(a,b)^outer(b,a),a,b)
                if V is None or any(linear(v) for v in V):continue
                u,v=V;C['linear_matches']+=1
                for orient,T in oriented(T0,H):
                    T^=cyc(a,a,u)^cyc(b,b,v)
                    q=(contr(T,transpose(a)),contr(T,transpose(b)))
                    C['oriented_radical_tests']+=1
                    for w0,R in alt_lookup(a,b).get(q,[]):
                        V=T^R;r=rankrows((V>>(81*i))&((1<<81)-1) for i in range(9))
                        C['radical_matches']+=1
                        if r<=7:
                            C['rankle7']+=1
                            if len(out)<100:out.append(dict(bases=H,a=a,b=b,u=u,v=v,w=w0,
                                           orientation=orient,rank=r,residual_hex=hex(V)))
    return C,out

def allcubes():
    B,F0,T0=ctor();C=Counter();out=[]
    for Z in product(*B):
        S=F0^reduce(xor,Z)
        if map_rank(S,3)!=2:continue
        Q=[(S>>(9*i))&511 for i in range(9)]
        if signature(Q,9)[1:3]!=(4,4):continue
        C['diagonal_profiles_rank2_support4']+=1
        H=[B[i][z] for i,z in enumerate(Z)]
        L=image_basis([sum((Q[j]>>i&1)<<j for j in range(9)) for i in range(9)])
        for a,b in permutations([L[0],L[1],L[0]^L[1]],2):
            h,g=decompose(S,a,b)
            V=[a,b,h,g]
            if any(linear(v) for v in V):continue
            base=[[BIL(u,v) for v in V] for u in V]
            for s1,s2 in product((0,1),repeat=2):
                s3=1^s1^s2
                P=[s1|(s1<<2)|8,s2*2|(s2<<2)|16,4|s1|(s2<<1),1,2]
                M=inv(P);J=[0,1,3,4]
                assert M[2]>>2&1 # BIL(c,c)=tr(c)=1
                if any(base[i][j]!=(M[r]>>s&1) for (i,r),(j,s) in product(enumerate(J),repeat=2)):continue
                C['gram_match']+=1
                for c in range(1,512):
                    if not linear(c):continue
                    if any(BIL(c,v)!=(M[2]>>j&1) for v,j in zip(V,J)):continue
                    if rankrows(V+[c])!=5:continue
                    a1=a^c;a2=b^c;a3=c;h3=h^g
                    w1=h^(s1*a1);w2=g^(s2*a2);w3=h3^(s3*a3)
                    K=cyc(a1,a1,w1)^cyc(a2,a2,w2)^cyc(a3,a3,w3)
                    C['central_rank4_matches']+=1
                    for o,T in oriented(T0,H):
                        V0=T^K;r=rankrows((V0>>(81*i))&((1<<81)-1) for i in range(9))
                        C['oriented_flatten_tests']+=1
                        if r<=4:
                            C['rankle4']+=1
                            if len(out)<100:out.append(dict(bases=H,a=(a1,a2,a3),w=(w1,w2,w3),orientation=o,rank=r,residual_hex=hex(V0)))
    return C,out

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);P.add_argument('--case',choices=('mixed','cubes'),required=True);a=P.parse_args()
    C,O=(mixed if a.case=='mixed' else allcubes)()
    Path(a.out).write_text(json.dumps(dict(counts=C,residues=O),indent=2));print(dict(C))
