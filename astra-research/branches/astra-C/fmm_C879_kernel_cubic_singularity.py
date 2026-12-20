from sympy import symbols, factor, Rational as Q, together, gcd, Poly, solve
n,S,C=symbols('n S C')
B=(n*n+3)/12/(n+1)
nr=(n-3)/(n+1)
for sign in (1,-1):
  A=(B+Q(1,2))/3
  f=n*(C+sign*A);g=nr*(C-sign*A)
  gg=[f+g,2*B*B-6*C*C+B+6*f*C,C*(1-4*B)-2*f*B]
  root=solve(gg[0],C)[0]
  polys=[factor(together(z.subs(C,root)).as_numer_denom()[0]) for z in gg[1:]]
  print(sign,"C factor",factor(root),"T,U numerators",polys,"gcd",factor(gcd(*polys)))
  print("special prefactor",factor(n+nr),"constant",factor(gg[0].subs(C,0)))
