"""Exact rank-one residual test after 9 complete symmetric S3 orbit terms."""
from pathlib import Path
from sympy import symbols,Poly,QQ,Matrix,factor,cancel,groebner,sqf_part
from sympy import resultant,solve
import sys,json,time

def run(p):
    t,h,k,z=symbols('t h k z');K=QQ.frac_field(h,k) if isinstance(p,int) else QQ.frac_field(h,k,p);l=p+2
    P=Poly(t**3-h*t*t+k*t-(l+h-k)/l,t,domain=K)
    N=Poly(l*t*t-(l*h+1)*t+h+l*k-1,t,domain=K)
    Q=Poly(k-h*t+t*t,t,domain=K)
    A=N+3;B=N+(p+3)-p*Q
    if N.gcd(P).degree()>0:raise AssertionError
    R=N.invert(P);R=(R*R).rem(P)
    def term(i):
        M=(A**(3-i)*B**i).rem(P)
        M=(M*R).rem(P)
        X=M.nth(2)
        return factor(6+(3*p if i in (0,3)else 0)-3*X)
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
    G=groebner([*nn,z*sat-1],z,k,h,domain=QQ if isinstance(p,int) else QQ.frac_field(p));print('basis',[(str(factor(x.as_expr())))for x in G.polys],flush=True)
    J=dict(weight=int(p)if isinstance(p,int)else str(p),binary_coefficients=list(map(str,H)),minors=list(map(str,Z)),saturation=str(factor(sat)),basis=[str(factor(x.as_expr()))for x in G.polys],scope='exact quotient residue derivation, assumes three distinct finite centered slopes and nonzero weights; rank10 would require binary rank≤1 after those nine orbit terms, not unconstrained')
    if not isinstance(p,int):J['elimination']=dict(k=str(v[0]),remaining=list(map(str,H0)),resultant=str(factor(resultant(*P0,h))))
    Path(f'B-E35-CROSS3-S3-ORBIT-RANK10-p{p}.json').write_text(json.dumps(J,indent=2)+'\n')
if __name__=='__main__':run(int(sys.argv[1])if sys.argv[1]!='p'else symbols('p'))
