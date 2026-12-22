from fractions import Fraction as F
from collections import defaultdict
from itertools import product
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f303-replay'))
from check_macro_operator import U,V,C,state,kron

GS=(0,3,2,3,2,1,1)
LIFT=(0,7,11,11,7,12,12)
def build():
    s=list(zip(U,V,C))
    macro=[tuple(kron(x,y) for x,y in zip(o,state(t,g))) for o,g in zip(s,GS) for t in s]
    def per(m,p,q):return [m[((i^p)*4)+(j^q)] for i,j in product(range(4),repeat=2)]
    def translate(term,h):
        i,j=divmod(h,4);p=(i//2)*2+j//2;q=(i%2)*2+j%2
        a,b,c=term
        return per(a,p,0),per(b,0,q),per(c,q,p)
    def k2x4(a,b):
        return [a[i//4*2+j//4]*b[(i%4)*4+j%4] for i,j in product(range(8),repeat=2)]
    bank=[tuple(k2x4(x,y) for x,y in zip(o,translate(t,g)))
                for o,g in zip(s,LIFT) for t in macro]
    assert len(bank)==7**3
    return bank

def build_and_certify():
    bank=build();n=64
    exact=defaultdict(int)
    E=[defaultdict(int) for _ in range(n)]
    for term in bank:
        rows=[[(i,t) for i,t in enumerate(m) if t] for m in term]
        for (i,u),(j,v),(x,w) in product(*rows):
            val=u*v*w
            exact[x,i,j]+=val
            E[x][i,j]+=abs(val)
    exact={ij:v for ij,v in exact.items() if v}
    expected={(j*8+i,i*8+k,k*8+j):1 for i,k,j in product(range(8),repeat=3)}
    assert exact==expected
    return E

def collatz(E,Q,steps=104):
    n=len(E);active=[]
    for e in E:
        rows=[[] for _ in range(2*n)]
        for (i,j),v in e.items():
            rows[i].append((n+j,v))
            rows[n+j].append((i,v))
        def mat(v):return [sum(c*v[j] for j,c in row) for row in rows]
        v=[1]*(2*n)
        for k in range(steps):v=[x+y for x,y in zip(v,mat(v))]
        u=mat(v); r=max(F(x,y) for x,y in zip(u,v))
        assert r<Q
        active.append((r,max(v).bit_length()))
    return max(active)

def main():
    E=build_and_certify()
    beta=F("3.120614")
    bound,bits=collatz(E,beta**3)
    # Tails optimized under the same V4 geometries, F303 independent replay.
    odd1=F('4.373')/beta
    odd2=(F('3.338301')/beta)**2
    assert max(odd1,odd2)<F('1.402')
    print(json.dumps(dict(status='PASS',macro_products=343,
                          exact_full_Brent_equations=64**3,positive_target_coeffs=8**3,
                          absolute_nonzero_coeffs=sum(map(len,E)),kernel_slices=len(E),
                          per_level_entry_base_upper=str(beta),macro_norm_upper_approx=float(bound),
                          macro_norm_upper_exact=str(bound),max_comparison_vector_bits=bits,
                          L_mod_3_tail_factor='1.402'),indent=2))
if __name__=='__main__':main()
