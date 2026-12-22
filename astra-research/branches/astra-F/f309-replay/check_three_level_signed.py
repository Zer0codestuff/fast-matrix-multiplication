from fractions import Fraction as F
from pathlib import Path
import sys,json
import numpy as np
sys.dont_write_bytecode=True
anc=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(anc/'astra-F'/'f307-replay'))
from check_three_level_operator import build
sys.path.insert(0,str(anc/'astra-F'/'f305-replay'))
from check_tight_even_gram import bareiss_positive
base=Path(__file__).resolve().parent

def diagonal_check(C,P):
    n=len(C)
    assert all(int(P[i,i])!=0 and all(int(v)==0 for v in P[i,i+1:]) for i in range(n))
    # Python-integer object multiplication: no fixed-width overflow or floating operation.
    v=P@C@P.T
    assert all(v[i,i]>sum(abs(x) for k,x in enumerate(v[i]) if k!=i) for i in range(n))
    return min(F(v[i,i]-sum(abs(x) for k,x in enumerate(v[i]) if k!=i),v[i,i]) for i in range(n))

def signed_max(U,V,W,weights):
    p=F('2.778')**3; piv=0;worst=F(0)
    for x,rec in enumerate(weights):
        ids=np.flatnonzero(W[:,x]).tolist();assert ids==rec['ids']
        assert all(abs(int(W[t,x]))==1 for t in ids)
        D=rec['denominator'];n=rec['weights'];m=len(n)
        assert len(ids)==m and min(n)>0 and D>0
        A=(U[ids]@U[ids].T).tolist();B=(V[ids]@V[ids].T).tolist()
        u,v=rec['top1000'],rec['bottom1000']
        worst=max(worst,F(u+v,2000));assert F(u+v,2000)<p
        Q1=[[u*n[i]*D*int(i==j)-1000*n[i]*n[j]*A[i][j] for j in range(m)] for i in range(m)]
        Q2=[[v*n[i]*int(i==j)-1000*D*B[i][j] for j in range(m)] for i in range(m)]
        piv+=len(bareiss_positive(Q1))+len(bareiss_positive(Q2))
    return p,piv,str(worst)

def signed_frob(U,V,W,r,produce):
    p=F('4.2375')**3
    D=r['denominator'];n=r['weights'];m=len(n);u,v=r['unpaired1000'],r['pair1000']
    assert len(U)==m==343 and min(n)>0 and D>0
    assert F(u*v,1000**2)<p*p
    b=((V@V.T)*(W@W.T)).tolist()
    C=np.array([[v*n[i]*D*int(i==j)-1000*n[i]*n[j]*b[i][j] for j in range(m)]for i in range(m)],dtype=object)
    pt=base/'paired_cholesky_integer.json'
    if produce:
        # Discovery only. A verifier never loads this optional floating branch.
        norm=max(abs(x) for row in C for x in row)
        L=np.linalg.cholesky(np.array(C,dtype=float)/float(norm))
        S=np.linalg.solve(L,np.eye(m));S=np.tril(S)
        P=np.array([[round(float(x)*2**36) for x in row] for row in S],dtype=object)
        pt.write_text(json.dumps(P.tolist())+'\n')
    Pdata=json.loads(pt.read_text())
    assert len(Pdata)==m and all(len(row)==m and all(type(x) is int for x in row) for row in Pdata)
    P=np.array(Pdata,dtype=object)
    gap=diagonal_check(C,P)
    # Singleton: round reciprocals up, so certified frame PSD-dominates the true one.
    M=10**9
    a=[(M*D+x-1)//x for x in n]
    A=U.tolist();k=len(A[0])
    S=[[u*M*int(i==j)-1000*sum(a[t]*A[t][i]*A[t][j] for t in range(m)) for j in range(k)] for i in range(k)]
    piv=len(bareiss_positive(S))
    return p,piv,float(gap),str(F(u*v,1000**2))

def finite(g,G,g1,G1,g2,G2,rows):
    R=[]
    for d,qq,cc in rows:
        u=F(1,d);q=F(qq)
        eta=(1+u)**15-1; eta1=(1+u)**5-1;eta2=(1+u)**10-1
        assert g+eta*G<q**3
        ratio=(eta/u)*G/(g-1)
        tail1=g1+eta1*G1*(1+1/u);tail2=g2+eta2*G2*(1+1/u)
        E=[1+ratio,(tail1+ratio)/q,(tail2+ratio)/q**2]
        assert max(E)<cc
        R.append(dict(u=str(u),base=str(q),prefactor=cc,upper_by_residue_mod3=list(map(float,E))))
    return R
def main():
    bank=build();U,V,W=np.array(bank,dtype=np.int64).transpose(1,0,2)
    r=json.loads((base/'rational_weights.json').read_text())
    p1,a,b=signed_max(U,V,W,r['max'])
    p2,c,d,e=signed_frob(U,V,W,r['frob'],'--produce-exact-witness' in sys.argv)
    R1=finite(p1,F('29.341'),F('3.564'),F('4.374'),F('2.944')**2,F('11.15'),
              [(1024,'2.797',23),(256,'2.853',24)])
    R2=finite(p2,F('4.588')**3,F('5.197'),F('6.25'),F('4.551')**2,F('31'),
              [(1024,'4.264',21),(256,'4.343',21)])
    print(json.dumps(dict(status='PASS',max_entry_signed_pivots=a,max_entry_macro_frame_upper=b,
                          Frobenius_singleton_pivots=c,Frobenius_pair_congruence_dimension=343,
                          Frobenius_pair_relative_diagonal_gap_min=d,
                          Frobenius_frame_product_bound=e,finite_max_entry=R1,finite_Frobenius=R2),indent=2))
if __name__=='__main__':main()
