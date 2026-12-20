"""Exact inverse self-pair of the real cosquare survivor in C856."""
import sympy as S
R=S.Rational;a=S.sqrt(3);i=S.I;d=i*a;om=(-1+d)/2;om2=(-1-d)/2
for sign in (-1,1):
 lam=R(3,2)+sign*a/2+i*(sign*R(3,2)-a/2)
 b=S.conjugate(lam);c=-sign*2*a/3
 B=S.Matrix([[0,2*om,0,0],[2*om2,0,0,0],[lam,b,c+R(1,2),1],[0,0,1,0]])
 u=S.simplify(S.expand_complex(om*b/(2*(1-om2))))
 w=S.conjugate(u)
 v=1
 q=S.simplify(-lam*u-b*w-c)
 pp=S.symbols('p',real=True)
 f=(pp+q)/2;g=(pp-q)/2
 polynomial=S.simplify(S.expand_complex(2*(u**3+w**3)+3*u*w-R(1,4)+3*f*g))
 assert S.simplify(polynomial-R(3,4)*(pp**2-1))==0
 for p in (1,-1):
    ff=f.subs(pp,p);gg=g.subs(pp,p)
    Q=S.Matrix([2*u*u+w+ff*lam,2*w*w+u+ff*b,u*w-R(1,4)+ff*gg+ff*c,gg+ff])
    paired=S.simplify(S.expand_complex((Q.T*B.inv()*Q)[0]))
    assert paired==-p
    print("phase",sign,"p",p,"inverse self",paired)
