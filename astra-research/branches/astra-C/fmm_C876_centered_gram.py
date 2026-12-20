from fmm_C875_equal_ratio_gram_scout import *
for ph in (0,2):
    diff,rho,_=build(ph,1,1)
    sigma=rho-diff[0]+diff[1]
    eta=rho-diff[0]
    A=cancel(Poly(rho,c).nth(2))
    C0=cancel(-Poly(rho,c).nth(1)/(2*A))
    E0=cancel(-Poly(sigma,e).nth(1)/(2*A))
    print("phase",ph,flush=True)
    for i,j,z in ((1,1,eta.diff(c,e)),(1,0,eta.diff(c)),(0,1,eta.diff(e)),(0,0,eta)):
        print(i,j,factor(z.subs({c:C0,e:E0},simultaneous=True)),flush=True)
