"""Finite exact obstruction to the sole mixed polar orbit plus one polar cube."""
import argparse,json
from functools import reduce
from itertools import product
from operator import xor
from pathlib import Path
from fmm_binary_cyclic_diagonal_template import independent_basis,diag_pack,quad,map_rank
from fmm_binary_cyclic_residual_cubes import assoc,pack,cyc

def outer(a,b):
    # Domain rows are a; codomain vectors are b.
    return diag_pack([(a>>i&1)*b for i in range(9)])

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    Q=json.loads(Path('C-FMM-108-F2-fixed-Cartan-diagonal-ranks.json').read_text())
    B=[]
    for row in Q['template']:
        B.append({diag_pack([quad(*v,f) for f in range(9)]):v for v in independent_basis(row['basis'])})
    F0=diag_pack([(0 if i==j else 1<<(3*j+i)) for i,j in product(range(3),repeat=2)])
    T0=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
    prof=0;directed=0;matched=0;O=[]
    for Z in product(*B):
        R=F0^reduce(xor,Z)
        if map_rank(R,3)>2:continue
        prof+=1
        H=[B[i][z] for i,z in enumerate(Z)]
        for p,(x,y,z) in enumerate(H):
            for d,u,v in ((x,y,z),(y,x,z),(z,x,y)):
                directed+=1
                S=R^outer(u^v,d)
                w=(S>>(9*((d&(-d)).bit_length()-1)))&511
                if S!=outer(d,w):continue
                matched+=1
                assert not(w&273).bit_count()%2
                for orientation in product((False,True),repeat=4):
                    G=[(x,z,y) if q else (x,y,z) for (x,y,z),q in zip(H,orientation)]
                    T=T0^reduce(xor,(cyc(*u) for u in G),0)
                    T^=cyc(d,d,w)^cyc(u,u,d)^cyc(v,v,d)
                    V=assoc(T)
                    O.append(dict(wedge_bases=H,polar=p,d=d,u=u,v=v,eta=w,orientation=orientation,residue_hex=hex(T),**V))
    out=dict(diagonal_profiles_leq2=prof,support_attempts=directed,matched_profiles=matched,
             orientation_tests=len(O),associative=sum(z['assoc'] for z in O),results=O)
    Path(a.out).write_text(json.dumps(out,indent=2));print({k:v for k,v in out.items() if k!='results'})
