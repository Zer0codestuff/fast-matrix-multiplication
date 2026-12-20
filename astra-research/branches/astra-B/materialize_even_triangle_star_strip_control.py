"""Exact same-mask even-square plus one extra output-column control."""
from pathlib import Path
from itertools import product
from fractions import Fraction as F
import gzip,sys,json,time
from install_E51_column_aggregate import load,read
from E35_odd_triangle_star_potential_materialize import verify

def run(even,odd):
    E=json.loads(Path(even).read_text());J=json.loads(Path(odd).read_text());t0=time.monotonic();n=E['shape'][0];S=(n,n,n+1);assert tuple(J['shape'])==S;M=[set(E[x+'_holes'])for x in 'ABC'];N=[set(J[x+'_holes'])for x in 'ABC'];assert M[0]==N[0] and M[2]==N[2] and not (M[1]or N[1]);
    with gzip.open(E['physical']['archive'],'rt')as f:s,r=load(f);U=list(map(read,f));assert s==(n,n,n)and r==len(U)
    W=[]
    for w,(A,B,C) in U:
        V=tuple((i+i//n,c)for i,c in B);W.append((w,(A,V,C)))
    for i,j in product(range(n),repeat=2):
        if i*n+j in M[0]:continue
        W.append((F(1),(((i*n+j,1),),((j*(n+1)+n,1),),((n*n+i,1),))))
    r1=len(W);assert r1==r+n*n-len(M[0]);stem=f'{n}x{n}x{n+1}_m{r1}_Q_B-EVEN-TRIANGLE-STAR-PLUS-STRIP-s{len(E["cutset"])}';V=verify(S,W,stem,N);C=dict(shape=S,rank=r1,exact_square=r,strip_products=r1-r,physical=V,source_even=even,comparison_odd=odd,odd_products=J['rank'],saving_of_odd=r1-J['rank'],scope='same A/B/C masks, even masked square with same exact triangle rule and independent final-column strip, not optimum',seconds=time.monotonic()-t0);Path(stem+'-certificate.json').write_text(json.dumps(C,indent=2)+'\n');print(C,flush=True)
if __name__=='__main__':run(*sys.argv[1:3])
