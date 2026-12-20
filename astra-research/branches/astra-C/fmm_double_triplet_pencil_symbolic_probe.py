"""Exact small parameter probe of the generic C734 pencil."""
from sympy import *
import argparse
P=argparse.ArgumentParser();P.add_argument('--p',default='2');P.add_argument('--q',default='3');P.add_argument('--orientation',type=int,default=-1);P.add_argument('--moments',type=int,default=5);a=P.parse_args();
if a.p=='symbolic':pp,q=symbols('p q');D=QQ.frac_field(pp,q)
elif a.p=='equilateral':
 q=symbols('q');omega=(-1+sqrt(-3))/2;pp=1+omega-omega*q;D=QQ.algebraic_field(omega).frac_field(q)
else:pp,q=Rational(a.p),Rational(a.q);D=QQ
l,s2,s3,z=symbols('l s2 s3 z')
F=Matrix([[1,1,1],[1,pp,pp/q],[1,q,pp]]);G=Matrix([[1,1,pp/q],[1,pp,pp],[1,q,1]]);s=Matrix([1,s2,s3]);T=-(G.T).inv()*F.T*s if a.p not in ('symbolic','equilateral') else -(G.T).inv(method='DM')*F.T*s;T=T.applyfunc(cancel)
assert cancel((G.T*T+F.T*s)[1])==0
he=lambda i,j:factor(sum(s[r]*s[(r+1)%3]*F[r,i]*F[(r+1)%3,j]+l*T[r]*T[(r+a.orientation)%3]*G[r,i]*G[(r+a.orientation)%3,j] for r in range(3)))
v,w=he(0,1),he(1,0);d=v-w
P0=prod(s)+l**2*prod(T);K=prod(s)*(pp-1)*(pp-q)*(q-1)/q;tau=prod(s)*F.det()+a.orientation*l*prod(T)*G.det()
# H=gf/3*he, raw cubic Kactual=gf*K and tauactual=gf/3*tau.
E=[he(1,1),he(1,2),he(2,1),he(0,2)-he(2,0),P0,d*tau-K*(v+w), (1+l)*K**2-l*d*d*he(2,2)/3]
E=[cancel(x).as_numer_denom()[0] for x in E[:a.moments]];tol=cancel(l*(1+l)*d*prod(T)*s2*s3).as_numer_denom()[0]
print('T=',T,flush=True);print('eq degrees',[Poly(x,l,s2,s3).total_degree() for x in E],flush=True)
H=groebner(E+[z*tol-1],z,l,s2,s3,domain=D,order='grevlex');print('GB',list(H),flush=True)
