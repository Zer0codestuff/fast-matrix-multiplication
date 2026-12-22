from fractions import Fraction as F
from itertools import product
from math import sqrt
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
from check_three_level_operator import build_and_certify
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f303-replay'))
from check_macro_operator import gram_rows
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f305-replay'))
from check_tight_even_gram import bareiss_positive

def compress(B,g,e,f):
    n=len(B);I=[i for i in range(n) if i<(i^g)]
    return [[[sum((-1)**(e*l+f*r)*B[x][i^(g*l)][j^(g*r)] for l,r in product(range(2),repeat=2))
              for j in I]for i in I]for x in I]

def fl(B,k):
    n=len(B)
    return [[B[x][i][j] for x,i,j in product(range(n),repeat=3) if [x,i,j][k]==l] for l in range(n)]

def odd_first_bound(B,g):
    for e,f,k in ((0,1,2),(1,0,1),(1,1,1)):
        W=compress(B,g,e,f)
        G=gram_rows(fl(W,k))
        piv=bareiss_positive([[2*40**2*int(i==j)-x for j,x in enumerate(row)] for i,row in enumerate(G)])
        assert len(piv)==32
    return 40

def transpose_inside(G,n):
    return [[abs(G[(i//n)*n+j%n][(j//n)*n+i%n]) for j in range(n*n)]
            for i in range(n*n)]

def pos_bound(H,q,steps=80):
    rows=[[(j,h) for j,h in enumerate(row) if h] for row in H]
    v=[1]*len(H)
    def mv(v):return [sum(val*v[j] for j,val in row) for row in rows]
    for _ in range(steps):v=[t+w for t,w in zip(mv(v),v)]
    assert min(v)>0
    z=mv(v)
    b=max(F(t,w) for t,w in zip(z,v))
    assert b<q*q
    return b

def lower(B,witness):
    a,b,c=witness;n=len(B)
    val=sum(B[i][j][k]*a[i]*b[j]*c[k] for i,j,k in product(range(n),repeat=3))
    den=4
    for v in witness:den*=sum(x*x for x in v)
    return F(val*val,den)

def main():
    E=build_and_certify()
    B=[[[E[x].get((i,j),0) for j in range(64)]for i in range(64)]for x in range(64)]
    for g in (9,36):
        assert all(B[x][i][j]==B[x^g][i^g][j^g] for x,i,j in product(range(64),repeat=3))
    odd=odd_first_bound(B,9)
    A=compress(B,9,0,0)
    I=[i for i in range(64) if i<(i^9)]
    assert all(I[j^20] in [I[j]^36,I[j]^36^9] for j in range(32))
    assert all(A[x][i][j]==A[x^20][i^20][j^20] for x,i,j in product(range(32),repeat=3))
    Q=compress(A,20,0,0)
    W=[[41684921, 39332720, 27606749, 22379933, 4760783, 4973277, 13192548, 14272356, 22777999, 29154313, 41474024, 38810898, 14170527, 13686233, 4799124, 4563824], [42230126, 38277871, 27691769, 27511756, 9269444, 8302208, 9571593, 9116486, 27279852, 26638708, 41596394, 37337067, 9402800, 8722522, 9233708, 8380408], [37530344, 40598496, 27885224, 27052460, 9857492, 7574161, 8336214, 10407613, 22793642, 31935152, 46985846, 31685915, 12208447, 5970783, 5295022, 11732879]]; lo=lower(Q,W)
    assert lo>(2*odd)**2
    assert lo>F("4.576749")**6
    m0=F("96.504");j0=F("49.317")
    out={}
    for e,f,k in ((0,0,0),(0,1,0),(1,0,0),(1,1,2)):
        T=compress(A,20,e,f);G=gram_rows(list(zip(*fl(T,k))))
        nu=(j0 if e or f else m0)
        q=pos_bound(transpose_inside(G,16),2*nu)
        out[f"{e}{f}"]={'mode':k,'bound_norm':str(nu),'cert_approx':float(q)**.5/2}
    assert j0>m0/2
    R=m0*m0+12*(j0-m0/2)**2
    beta=F("4.588")
    assert R<beta**6
    tail=max(F('5.700734')/beta,F('4.894320750')**2/beta**2)
    assert tail<F('1.243')
    print(json.dumps(dict(status='PASS',first_symmetry_generators=[9,36],first_odd_upper=odd,
                          second_compression_generator=20,even_plus_rank_one_lower=float(lo)**.5,
                          rank_one_fixed_witness=W,second_partial_gram_certificates=out,
                          macro_Frobenius_per_level_upper=str(beta),macro_norm_squared_upper=str(R),
                          L_mod_3_tail_factor='1.243'),indent=2))
if __name__=='__main__':main()
