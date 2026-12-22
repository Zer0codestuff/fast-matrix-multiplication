from fractions import Fraction as F
from pathlib import Path
from itertools import product
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f303-replay'))
from check_macro_operator import U,V,C,state,kron,brent,kernel,flatten,gram_rows

def transpose_inside(G,n):
    return [[G[(i//n)*n+j%n][(j//n)*n+i%n] for j in range(n*n)]
            for i in range(n*n)]

def pos_bound(H,D,claimed,steps=64):
    assert all(H[i][j]>=0 and H[i][j]==H[j][i] for i,j in product(range(len(H)),repeat=2))
    rows=[[(j,h) for j,h in enumerate(row) if h] for row in H]
    v=[1]*len(H)
    def mv(v):return [sum(val*v[j] for j,val in row) for row in rows]
    for _ in range(steps):v=[t+D*w for t,w in zip(mv(v),v)]
    assert min(v)>0
    z=mv(v)
    q=max(F(t,D*w) for t,w in zip(z,v))
    assert q<claimed**2
    return {'strict_claimed_injective_norm_upper':str(claimed),'perron_lambda_upper_approx':float(q),
            'positive_weight_bits':max(v).bit_length(),'norm_upper_via_collatz_approx':float(q)**.5}

def cert_redistribution(G,n):
    pin=Path(__file__).with_name('optimized_allocations.tsv')
    lines=pin.read_text().splitlines();D=int(lines[0])
    H=[[D*x for x in row] for row in G]
    dat={}
    for l in lines[1:]:
        a,b,c,d,z=map(int,l.split())
        assert (a,b,c,d) not in dat
        dat[a,b,c,d]=z
    verified=0
    for i,ip,j,jp in product(range(n),repeat=4):
        if not (i<ip and j<jp):continue
        a,b,c,d=i*n+j,ip*n+jp,i*n+jp,ip*n+j
        s=G[a][b]+G[c][d]
        if not s:
            assert (a,b,c,d) not in dat
            continue
        z=dat.pop((a,b,c,d));assert 0<=z<=D*s
        H[a][b]=H[b][a]=z
        H[c][d]=H[d][c]=D*s-z
        verified+=1
    assert not dat
    for a,b in product(range(n*n),repeat=2):
        i,j=divmod(a,n);ip,jp=divmod(b,n)
        if i==ip or j==jp: assert H[a][b]==D*G[a][b]
        else:
            c,d=i*n+jp,ip*n+j
            assert H[a][b]+H[c][d]==D*(G[a][b]+G[c][d])
    return H,D,verified

def main():
    seed=list(zip(U,V,C));gs=(0,3,2,3,2,1,1)
    macro=[tuple(kron(x,y) for x,y in zip(o,state(t,g))) for o,g in zip(seed,gs) for t in seed]
    assert brent(macro,4)==4096
    E=kernel(seed);F0=flatten(E);G=gram_rows(list(zip(*F0)))
    s=F('5.700734')
    one=pos_bound(transpose_inside(G,4),1,s)
    Em=kernel(macro);F1=flatten(Em);G=gram_rows(list(zip(*F1)))
    pt=pos_bound(transpose_inside(G,16),1,F('4.957354')**2)
    H,D,nrect=cert_redistribution(G,16)
    b=F('4.941676')
    opt=pos_bound(H,D,b*b)
    assert s/b<F('1.154')
    print(json.dumps(dict(status='PASS',macro_Brent=4096,positive_edge_rectangle_count=nrect,
                          allocations_denominator=D,standard_tail=one,
                          macro_partial_transpose=pt,macro_optimized=opt,
                          macro_per_level_Frobenius_base=str(b),odd_tail_prefactor='1.154'),indent=2))
if __name__=='__main__':main()
