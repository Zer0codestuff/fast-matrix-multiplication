from fmm_C875_equal_ratio_gram_scout import *
for ph in (0,2):
    diff,rho,_=build(ph,1,1)
    sigma=rho-diff[0]+diff[1]
    eta=rho-diff[0]
    rho,sigma,eta=(cancel(z.subs(m,n)) for z in (rho,sigma,eta))
    A=cancel(Poly(rho,c).nth(2))
    C0=cancel(-Poly(rho,c).nth(1)/(2*A))
    E0=cancel(-Poly(sigma,e).nth(1)/(2*A))
    x=symbols('x',real=True)
    for sign in (-1,1):
        gap=factor((rho-eta).subs({c:C0+x,e:E0+sign*x},simultaneous=True))
        print("phase",ph,"sign",sign, "gap",gap,flush=True)
        for N in (Q(-9,2),-4,-2,Q(-1,2),Q(1,2),1,2,4,5,8):
            for D in ((Q(-7,2),-2,Q(-1,2),Q(5,2),3,5,10) if ph==0 else (Q(-7,2),-2,Q(-1,2),Q(1,8),Q(1,4),Q(1,3))):
                g=gap.subs({n:N,d:D})
                pp=Poly(g,x)
                if pp.is_zero:
                    if rho.subs({n:N,d:D,c:C0.subs({n:N,d:D})})>0:
                        print("identically zero pilot",N,D,"use x=0",flush=True); quit()
                    continue
                roots=pp.all_roots()
                for rt in roots:
                    if rt.is_real and rho.subs({n:N,d:D,c:C0.subs({n:N,d:D})+rt}).evalf()>0:
                        print("feasible pilot",N,D,"x=",rt,"rho=",factor(rho.subs({n:N,d:D,c:C0.subs({n:N,d:D})+rt})),flush=True); quit()
