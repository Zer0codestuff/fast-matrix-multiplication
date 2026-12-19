"""Finite exact completion of the integral-local common-residue five-pole mixed case."""
import argparse,json
from functools import reduce
from itertools import product,permutations
from operator import xor
from pathlib import Path
from collections import Counter
from fmm_binary_cyclic_diagonal_template import independent_basis,diag_pack,quad,map_rank,rankrows,bits
from fmm_binary_cyclic_four_coalescent import BIL,linear
from fmm_binary_cyclic_residual_cubes import pack,cyc,transpose
from fmm_binary_cyclic_one_orbit_pole import outer
from fmm_binary_cyclic_five_mixed_transverse import contr

def residual_f(S,d):
    k=(d&(-d)).bit_length()-1
    row=[(S>>(9*i))&511 for i in range(9)]
    outs=[x^(((d>>i)&1)*row[k]) for i,x in enumerate(row)]
    if not any(outs):return [0,d]
    p=next(x for x in outs if x)
    return [p] if not linear(p) else []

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
            for d,u,v in permutations((x,y,z)):
                R=S^outer(u^v,d)
                for f in residual_f(R,d):
                    F=R^outer(f,f); j=(d&(-d)).bit_length()-1
                    xi=(F>>(9*j))&511
                    if F!=outer(d,xi) or linear(xi):continue
                    C['linear_matches']+=1
                    for orientation in product((False,True),repeat=4):
                        Z=[(x,z,y) if q else (x,y,z) for (x,y,z),q in zip(H,orientation)]
                        # Nonpolar three wedge orbits admit either orientation.
                        # The polar wedge follows the ordered expression of β(x,σy),
                        # so use precisely O(d,u,v) for this marked choice.
                        Z[p]=(d,u,v)
                        T=T0^reduce(xor,(cyc(*u) for u in Z),0)^pack(f,f,f)^cyc(u,u,d)^cyc(v,v,d)
                        for h in range(1,512):
                            if not linear(h) or not BIL(h,d):continue
                            eta=xi^h^d
                            assert linear(eta)
                            V=T^cyc(d,d,eta)^cyc(h,h,d)
                            C['oriented_radical_tests']+=1
                            if contr(V,transpose(d)) or contr(V,transpose(h)):continue
                            C['radical_matches']+=1
                            k=rankrows((V>>(81*i))&mask for i in range(9))
                            if k<=7:
                                C['rankle7']+=1
                                if len(out)<100:out.append(dict(bases=H,polar=p,d=d,u=u,v=v,f=f,xi=xi,h=h,
                                     orientation=orientation,flatten_rank=k,residual_hex=hex(V)))
    res=dict(counts=C,residuals=out)
    Path(a.out).write_text(json.dumps(res,indent=2));print(dict(C))
