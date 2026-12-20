from fmm_C875_equal_ratio_gram_scout import *
from sympy import resultant
z = lambda x : (x+3)*(x*x+3)/(36*(x-1)*(x+1))
for phase in (0,2):
  vp,rho,_=build(phase,1,1)
  g=[factor(together(t.subs({c:-z(n),e:z(m)},simultaneous=True))) for t in vp]
  for i,t in enumerate(g): print("phase",phase,"eq",i,t,flush=True)
  print("rho", factor(together(rho.subs(c,-z(n)))),flush=True)
  ns=[Poly(t.as_numer_denom()[0],d).primitive()[1].as_expr() for t in g]
  print("d resultant",factor(resultant(*ns,d)),flush=True)
