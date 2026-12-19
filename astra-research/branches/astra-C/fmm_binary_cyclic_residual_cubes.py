"""Exact cubic consistency on the 36 rank-one diagonal residuals of the Cartan template."""
import argparse,json
from collections import Counter
from itertools import product
from pathlib import Path
from functools import reduce
from operator import xor
from fmm_binary_cyclic_diagonal_template import bits,rankrows

def pack(a,b,c):
    return sum(1<<(81*i+9*j+k) for i,j,k in product(bits(a),bits(b),bits(c)))
def cyc(a,b,c):
    return pack(a,b,c)^pack(b,c,a)^pack(c,a,b)

def transpose(v):
    return sum(((v>>(3*i+j))&1)<<(3*j+i) for i,j in product(range(3),repeat=2))

def assoc(T):
    F=[[transpose((T>>(81*i+9*j))&511) for j in range(9)] for i in range(9)]
    assert all(F[i][j]==F[j][i] for i,j in product(range(9),repeat=2))
    E=(1<<0)|(1<<4)|(1<<8)
    assert all(reduce(xor,(F[i][j] for j in bits(E)),0)==1<<i for i in range(9))
    assert all(F[i][i]==1<<i for i in range(9))
    for i,j,k in product(range(9),repeat=3):
        L=reduce(xor,(F[p][k] for p in bits(F[i][j])),0)
        R=reduce(xor,(F[i][p] for p in bits(F[j][k])),0)
        if L!=R:return dict(assoc=False,first_identity_witness=(i,j,k),left=L,right=R)
    return dict(assoc=True)

if __name__=='__main__':
    P=argparse.ArgumentParser();P.add_argument('--out',required=True);a=P.parse_args()
    Q=json.loads(Path('C-FMM-108-F2-diagonal-rank1-profiles.json').read_text())
    target=sum(1<<(81*(3*i+j)+9*(3*j+k)+(3*k+i)) for i,j,k in product(range(3),repeat=3))
    E=(1<<0)|(1<<4)|(1<<8);mask=(1<<81)-1
    C=Counter();three=[];four=[]
    for aa,w,Z in Q:
        assert aa and w and aa!=w and not(aa&E).bit_count()%2 and not(w&E).bit_count()%2
        for orientation in product((False,True),repeat=4):
            Z0=[(x,z,y) if r else (x,y,z) for (x,y,z),r in zip(Z,orientation)]
            T=target^reduce(xor,(cyc(*u) for u in Z0),0)
            M=T^cyc(aa,aa,w)
            A=assoc(M)
            three.append(dict(a=aa,w=w,orientation=orientation,remaining_cube_tensor_hex=hex(M),**A))
            C['three_assoc_true' if A['assoc'] else 'three_assoc_false']+=1
            for b in range(1,512):
                if (b&E).bit_count()%2!=1:continue
                c=aa^b
                assert c not in (0,b) and w not in (b,c,aa)
                K=cyc(b,b,w)^cyc(c,c,w)^pack(b,b,b)
                V=T^K
                B=reduce(xor,((V>>(81*i))&mask for i in bits(E)),0)
                r=rankrows((B>>(9*j))&511 for j in range(9))
                C['four_checked']+=1
                if r!=6:continue
                C['four_central_rank_6']+=1
                f=rankrows((V>>(81*i))&mask for i in range(9))
                if f!=6:continue
                C['four_flatten_rank_6']+=1
                four.append(dict(a=aa,h=w,a1=b,a2=c,orientation=orientation,residual_hex=hex(V),central_rank=r,flatten=f))
    Path(a.out).write_text(json.dumps(dict(counts=C,three=three,four=four),indent=2));print(dict(C))
