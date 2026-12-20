"""Infinite centred slope reduced by A/B swap to one slope zero."""
from sympy import symbols,solve,factor,gcd,resultant,QQ,Poly,groebner
from pathlib import Path
import json,sys
p,h,s=symbols('p h s');l=(symbols('l')if sys.argv[1]=='l'else int(sys.argv[1]))if len(sys.argv)>1 else 3;L=l-1;la=p+L
k=1+(p+l)/(h-1);al=(k-1)/(h*(h-k));be=(h-1)/(k*(k-h));ga=la-al-be
a,b=(k+L)/(k-1),(k+la)/(k-1);c,d=(h+L)/(h-1),(h+la)/(h-1)
e,f=(la-al*a-be*c)/ga,(L-al*b-be*d)/ga
R=[(ga,0,e,f),(al,h,a,b),(be,k,c,d)]
H=[factor(l*L+(l*p if i in (0,3)else 0)-l*sum(w*x**(3-i)*y**i for w,t,x,y in R))for i in range(4)]
A,B,C,D=H;Q=[factor(B*D-C*C),factor(B*C-A*D),factor(A*C-B*B)];Z=[v.as_numer_denom()[0]for v in Q]
print('coeffs',list(map(str,H)),flush=True);print('minors',list(map(str,Q)),flush=True)
U=QQ.frac_field(p,*([]if isinstance(l,int)else [l]));P=[Poly(v,h,domain=U)for v in Z];G=gcd(gcd(P[0],P[1]),P[2]);print('gcd',str(factor(G.as_expr())),flush=True)
print('resultant first/last',factor(resultant(P[0],P[2],h)),flush=True)
J=dict(coefficients=list(map(str,H)),minors=list(map(str,Q)),gcd=str(factor(G.as_expr())),first_last_resultant=str(factor(resultant(P[0],P[2],h))))
Path(f'B-E35-CROWN-ORBIT-RESIDUAL-RANK1-INFINITE-l{l}.json').write_text(json.dumps(J,indent=2)+'\n')
