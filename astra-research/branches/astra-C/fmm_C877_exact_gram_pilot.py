from fmm_C875_equal_ratio_gram_scout import *
from sympy import sqrt
ph=0
N=Q(-2)
D=Q(-7,2)
delta,rho,(rk,sk,rr,s2,rs)=build(ph,1,1)
sigma = rho-delta[0]+delta[1]
eta = rho-delta[0]
values={n:N,m:N,d:D}
r0=Poly(rho.subs(values),c)
s0=Poly(sigma.subs(values),e)
cx=factor(-r0.nth(1)/(2*r0.nth(2)))
ex=factor(-s0.nth(1)/(2*s0.nth(2)))
x=-Q(11,84)+sqrt(231)/252
values.update({c:cx+x,e:ex-x})
v=factor(rho.subs(values))
assert factor(sigma.subs(values)-v)==0
assert factor(eta.subs(values)-v)==0
assert factor(v-(38+3*sqrt(231))/252)==0
print("phase",ph,"n=m",N,"d",D,"c",factor(values[c]),"e",factor(values[e]),"Gram remainder",v)
for name,u in [("A",rk),("B",sk),("rr",rr),("ss",s2),("rs",rs)]:
    vv=u.subs(values)
    print(name,vv.applyfunc(factor) if isinstance(vv,Matrix) else factor(vv))
