"""Finite exact completion of the five-pole mixed case with leading W."""
import argparse,json
from functools import reduce,lru_cache
from itertools import product,permutations
from operator import xor
from pathlib import Path
from collections import Counter
from fmm_binary_cyclic_diagonal_template import independent_basis,diag_pack,quad,map_rank,rankrows,bits
from fmm_binary_cyclic_four_coalescent import BIL,linear
from fmm_binary_cyclic_residual_cubes import pack,cyc,transpose
from fmm_binary_cyclic_one_orbit_pole import outer

def decompose(S,d,u):
    # Recover S=d⊗Wd+u⊗Wu. Pick two input coordinates on which (d,u) is independent.
    cols=[(S>>(9*i))&511 for i in range(9)]
    M={((d>>i)&1)|(((u>>i)&1)<<1):cols[i] for i in range(9)}
    keys=set(M)-{0};assert len(keys)>=2
    Wd=M.get(1,M.get(2,0)^M.get(3,0));Wu=M.get(2,M.get(1,0)^M.get(3,0))
    if S!=outer(d,Wd)^outer(u,Wu):return None
    return Wd,Wu

def possible_f(S,d,u):
    sub=[0,d,u,d^u]
    rows=[(S>>(9*i))&511 for i in range(9)]
    ev=[((d>>i)&1)|(((u>>i)&1)<<1) for i in range(9)]
    K=[]
    for j in range(9):
        a,b,c=1<<j,ev[j],rows[j]
        for x,y,z in K:
            if b and (b.bit_length()==y.bit_length()):a^=x;b^=y;c^=z
        if b:
            K.append((a,b,c));K.sort(key=lambda t:t[1],reverse=True)
        elif c:return [] if linear(c) or c in sub else [c]
    # No image outside <d,u>: any allowed f must lie in the same span.
    return sub

def contr(T,x):
    return reduce(xor,((T>>(81*i))&((1<<81)-1) for i in bits(x)),0)

@lru_cache(maxsize=1024)
def alt_lookup(d,u):
    ds,us=transpose(d),transpose(u);E={}
    for b in range(1,512):
        if not linear(b):continue
        X=cyc(d,b,u)^cyc(b,d,u)
        q=(contr(X,ds),contr(X,us))
        E.setdefault(q,[]).append((b,X))
    return E

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    Q=json.loads(Path('C-FMM-108-F2-fixed-Cartan-diagonal-ranks.json').read_text())
    B=[]
    for r in Q['template']:
        B.append({diag_pack([quad(*v,f) for f in range(9)]):v for v in independent_basis(r['basis'])})
    F0=diag_pack([(0 if i==j else 1<<(3*j+i)) for i,j in product(range(3),repeat=2)])
    T0=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
    mask=(1<<81)-1;C=Counter();out=[]
    for X in product(*B):
        S=F0^reduce(xor,X)
        if map_rank(S,4)>3:continue
        C['diagonal_profiles_rankle3']+=1
        H=[B[i][z] for i,z in enumerate(X)]
        for p,(x,y,z) in enumerate(H):
            for d,u,w in permutations((x,y,z)):
                # For central residual rank <=8, the trace pairing must be nonzero.
                if not BIL(d,u):continue
                for f in possible_f(S,d,u):
                    D=decompose(S^outer(f,f),d,u)
                    if D is None:continue
                    Wd,Wu=D
                    if Wu not in (0,d,u,d^u) or linear(Wd):continue
                    C['linear_matches']+=1
                    # Select C=Wd+u so that H carries U⊗u or U⊗d and the
                    # unavoidable central mixed B=D⊗U+U⊗D is already subtracted.
                    # Remaining exact choice H on a,d span is two cubics whose
                    # quadratic diagonal encompasses every mixed degree.
                    eta=Wd^u
                    h0=0;h1=0
                    h2=int(Wu^d in (d,d^u));h3=int(Wu^d in (u,d^u))
                    HC=(cyc(d,u,u) if h2 else 0)^(pack(u,u,u) if h3 else 0)
                    assert outer(d,eta)^outer(d,u)^outer(u,d)^(outer(u,d) if h2 else 0)^(outer(u,u) if h3 else 0)^outer(f,f)==S
                    for orientation in product((False,True),repeat=4):
                        Z=[(x,z,y) if q else (x,y,z) for (x,y,z),q in zip(H,orientation)]
                        T=T0^reduce(xor,(cyc(*u) for u in Z),0)^cyc(d,d,eta)^HC^pack(f,f,f)
                        # A residual tensor of at most seven cubes with rank-seven
                        # central slice annihilates its radical in all modes.
                        q=(contr(T,transpose(d)),contr(T,transpose(u)))
                        C['oriented_radical_tests']+=1
                        for b,X in alt_lookup(d,u).get(q,[]):
                            X0=T^X
                            k=rankrows((X0>>(81*i))&mask for i in range(9))
                            C['oriented_flatten_tests']+=1
                            if k<=7:
                                C['rankle7']+=1
                                if len(out)<100:out.append(dict(bases=H,polar=p,d=d,u=u,w=w,f=f,eta=eta,
                                    orientation=orientation,b=b,flatten_rank=k,residual_hex=hex(X0)))
    res=dict(counts=C,residuals=out)
    Path(a.out).write_text(json.dumps(res,indent=2));print(dict(C))
