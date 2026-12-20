"""Exact rank-one residual test after 9 complete symmetric S3 orbit terms."""
from pathlib import Path
from sympy import symbols,Poly,QQ,Matrix,factor,cancel,groebner,sqf_part
from sympy import resultant,solve
import sys,json,time

def run(p,l=3):
    t,h,k,z=symbols('t h k z');K=QQ.frac_field(h,k,*(X for X in (p,l)if not isinstance(X,int)));la=p+l-1
    P=Poly(t**3-h*t*t+k*t-(la+h-k)/la,t,domain=K)
    N=Poly(la*t*t-(la*h+1)*t+h+la*k-1,t,domain=K)
    Q=Poly(k-h*t+t*t,t,domain=K)
    A=N+l;B=N+(p+l)-p*Q
    if N.gcd(P).degree()>0:raise AssertionError
    R=N.invert(P);R=(R*R).rem(P)
    def term(i):
        M=(A**(3-i)*B**i).rem(P)
        M=(M*R).rem(P)
        X=M.nth(2)
        return factor(l*(l-1)+(l*p if i in (0,3)else 0)-l*X)
    H=list(map(term,range(4)));print('coeffs',list(map(str,H)),flush=True)
    A,B,C,D=H
    Z=[factor(B*D-C*C),factor(B*C-A*D),factor(A*C-B*B)]
    print('minors',list(map(str,Z)),flush=True)
    nn=[u.as_numer_denom()[0]for u in Z if u]
    if not isinstance(p,int):
        v=solve(nn[-1],k);assert len(v)==1
        H0=[factor(q.subs(k,v[0]))for q in nn[:-1]]
        P0=[q.as_numer_denom()[0]for q in H0]
        print('eliminate k',list(map(str,H0)),'resultant',factor(resultant(*P0,h)),flush=True)
    # Rational chart needs 3 distinct roots and nonzero three weights.
    sat=sqf_part(P.discriminant()*P.resultant(N));sat=sat.as_numer_denom()[0]
    G=groebner([*nn,z*sat-1],z,k,h,domain=QQ.frac_field(*(X for X in (p,l)if not isinstance(X,int))) if not isinstance(p,int)or not isinstance(l,int) else QQ);print('basis',[(str(factor(x.as_expr())))for x in G.polys],flush=True)
    J=dict(names=int(l)if isinstance(l,int)else str(l),weight=int(p)if isinstance(p,int)else str(p),binary_coefficients=list(map(str,H)),minors=list(map(str,Z)),saturation=str(factor(sat)),basis=[str(factor(x.as_expr()))for x in G.polys],scope='exact quotient residue derivation, assumes three distinct finite centered slopes and nonzero weights; rank10 would require binary rank≤1 after those nine orbit terms, not unconstrained')
    if not isinstance(p,int):J['elimination']=dict(k=str(v[0]),remaining=list(map(str,H0)),resultant=str(factor(resultant(*P0,h))))
    Path(f'B-E35-CROWN-ORBIT-RESIDUAL-RANK1-l{l}-p{p}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if sys.argv[1]!='p'else symbols('p'),(symbols('l')if sys.argv[2]=='l'else int(sys.argv[2]))if len(sys.argv)>2 else 3)
