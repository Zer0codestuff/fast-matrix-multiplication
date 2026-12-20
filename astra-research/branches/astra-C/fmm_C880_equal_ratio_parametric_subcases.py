from fmm_C875_equal_ratio_gram_scout import *
from sympy import resultant
z = lambda x : (x+3)*(x*x+3)/(36*(x-1)*(x+1))
for phase,branch,ms in ((0,'equal',n),(0,'minus1-hyperbola',(n+3)/(n-1)),(2,'plus1-hyperbola',(3-n)/(n+1))):
    vp,rho,_=build(phase,1,1)
    g=[factor(together(t.subs({c:-z(n),e:z(m)},simultaneous=True).subs(m,ms))) for t in vp]
    print('case',phase,branch,'eqs',g,flush=True)
    rr=factor(together(rho.subs(c,-z(n)).subs(m,ms)))
    print('rho',rr,flush=True)
    pairs=[Poly(t.as_numer_denom()[0],d).primitive() if t!=0 else (0,Poly(0,d)) for t in g]
    print('contents',[factor(u) for u,_ in pairs],flush=True)
    ns=[p.as_expr() for _,p in pairs]
    if all(ns) and branch!='equal':
        res=factor(resultant(*ns,d))
        expect={
          'minus1-hyperbola':9*(n-3)**2*(n+1)**4*(n*n-3)*(n*n+3)**3*(n*n-6*n-3),
          'plus1-hyperbola':9*(n-1)**4*(n+3)**2*(n*n-3)*(n*n+3)**3*(n*n+6*n-3)
        }[branch]
        assert factor(res-expect)==0
        assert all(factor(u) in (n*n+3,-n*n-3) or factor(u-(n*n+3))==0 or factor(u+(n*n+3))==0 for u,_ in pairs)
        print('resultant',res,flush=True)
