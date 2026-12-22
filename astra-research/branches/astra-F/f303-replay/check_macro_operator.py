from fractions import Fraction as F
from itertools import product
from pathlib import Path
import sys,json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'f295-replay'))
from check_strassen_valuation import U,V,C,state,kron,brent

def kernel(bank):
    n=len(bank[0][0])
    return [[[sum(abs(a[i]*b[j]*c[x]) for a,b,c in bank)
              for j in range(n)] for i in range(n)] for x in range(n)]

def flatten(E):
    return [[z for row in e for z in row] for e in E]

def gram_rows(E):
    return [[sum(x*y for x,y in zip(u,v)) for v in E] for u in E]

def ldl_pos(G,q):
    # Prove q^2 I - G strictly positive by the exact diagonal pivots.
    A=[[q*q*int(i==j)-x for j,x in enumerate(row)] for i,row in enumerate(G)]
    piv=[]
    for i in range(len(G)):
        v=A[i][i];assert v>0
        piv.append(v)
        tail=[A[j][i] for j in range(i+1,len(G))]
        for j in range(i+1,len(G)):
            for k in range(i+1,len(G)):
                A[j][k]-=tail[j-i-1]*tail[k-i-1]/v
    return min(piv)

def spectral_probe(G):
    v=[1.0]*len(G)
    for _ in range(120):
        t=[sum(x*y for x,y in zip(row,v)) for row in G]
        m=max(t);v=[x/m for x in t]
    return m**.5

def positive_cert(E,qentry,qF):
    g=[gram_rows(list(zip(*e))) for e in E]
    gf=gram_rows(flatten(E))
    p=[ldl_pos(z,qentry) for z in g]
    pf=ldl_pos(gf,qF)
    return dict(entry_slice_count=len(p),slice_positive_pivots=sum(len(E) for z in p),
                Frobenius_positive_pivots=len(E),entry_norm_upper=str(qentry),
                Frobenius_norm_upper=str(qF),smallest_slice_pivot_approx=float(min(p)),
                smallest_Frobenius_pivot_approx=float(pf),
                approx_max_entry_operator=max(map(spectral_probe,g)),approx_full_operator=spectral_probe(gf))

def main():
    seed=list(zip(U,V,C));gs=(0,3,2,3,2,1,1)
    macro=[tuple(kron(x,y) for x,y in zip(s,state(t,g)))
           for s,g in zip(seed,gs) for t in seed]
    n1=sum(brent([state(t,g) for t in seed],2) for g in range(4))
    n2=brent(macro,4)
    assert (n1,n2)==(256,4096)
    bmax,bF=F('3.338301'),F('5.481306')
    smax,sF=F('4.373'),F('6.200')
    E=kernel(seed);M=kernel(macro)
    B=[positive_cert(E,smax,sF),positive_cert(M,bmax*bmax,bF*bF)]
    assert smax/bmax<F('1.311') and sF/bF<F('1.132')
    # For the output-wise force, the Frobenius triangle proxy is genuinely larger.
    # Group t0 (Euclidean product-of-norms 2), the six other terms (sqrt(2)).
    old=[]
    for x in range(16):
        co=[sum(abs(c[x])*(4 if 0==a%7==a//7 else 2) for a,(_,_,c) in enumerate(macro)
                if (a%7==0)==(a//7==0)),
            sum(abs(c[x])*2 for a,(_,_,c) in enumerate(macro) if (a%7==0)!=(a//7==0))]
        old.append(co)
    print(json.dumps(dict(status='PASS',root=0,child_orientations=gs,
                          exact_one_level_equations=n1,exact_macro_equations=n2,
                          single_and_double_certificates=B,
                          one_level_entry_base_upper=str(bmax),one_level_Frobenius_base_upper=str(bF),
                          same_macro_triangle_weight_coefficients_a_plus_b_sqrt2=old),indent=2))
if __name__=='__main__':main()
