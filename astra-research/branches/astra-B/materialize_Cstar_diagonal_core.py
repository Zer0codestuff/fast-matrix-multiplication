"""Generate canonical exact LITA vertex core with all three matrix diagonals zero."""
from pathlib import Path
from fractions import Fraction as F
import gzip,json,sys
from compile_E35_odd_steiner import construct,ROOT
from install_E51_column_aggregate import load,read,normalize
from E35_odd_triangle_star_potential_materialize import verify

def run(n):
    odd=n%2
    m=construct.read_lita(ROOT/'.local/ref'/('lita_odd.py' if odd else 'lita.py'),odd=bool(odd));X=construct.square(m,n)
    src=Path(f'{n}x{n}x{n}_m{X.rank}_Q_B-CSTAR-CANONICAL-INNER-LITA.txt.gz')
    if not src.is_file():X.write(src)
    D={i*n+i for i in range(n)}
    with gzip.open(src,'rt')as f:S,r=load(f);U=list(map(read,f));assert len(U)==r and S==(n,n,n)
    T=[]
    for w,R in U:
        Z=[normalize({i:F(v)for i,v in W if i not in D})for W in R]
        if all(c for c,_ in Z):T.append((w*Z[0][0]*Z[1][0]*Z[2][0],tuple(tuple(X)for c,X in Z)))
    stem=f'{n}x{n}x{n}_m{len(T)}_Q_B-CSTAR-CANONICAL-DIAGONAL-INNER-PROJECTION'
    F0=verify(S,T,stem,[D]*3)
    J=dict(source=str(src),rank=len(T),unmasked_stock_rank=r,deleted_by_diagonal_masks=r-len(T),physical=F0)
    Path(stem+'-certificate.json').write_text(json.dumps(J,indent=2)+'\n');print(J,flush=True)
if __name__=='__main__':run(int(sys.argv[1]))
