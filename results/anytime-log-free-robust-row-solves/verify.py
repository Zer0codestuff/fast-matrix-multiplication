from fractions import Fraction as F
from collections import Counter
import itertools, math,json,random
C=Counter(); rng=random.Random(58291)
def ck(k,t):
    assert t,k
    C[k]+=1
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def add(x,y):return tuple(a+b for a,b in zip(x,y))
def scale(a,x):return tuple(a*b for b in x)
def sub(x,y):return add(x,scale(-1,y))
def norm2(x):return dot(x,x)
def clip(r,t):return min(t,max(-t,r))
def basis(n,j,sg):return tuple(F(sg if k==j else 0) for k in range(n))
# Scalar clipping, including literal arbitrarily large corrupt labels.
for r in [F(i,13) for i in range(-40,41)]+[F(10)**100,-F(10)**100]:
    for q in range(1,18):
        t=F(q,17)
        ck('clean_clip_square',r*clip(r,t)>=t*abs(r)-t*t/4)
        for c in [F(0),F(1,5),F(10)**100,-F(10)**90]:
            ck('adversarial_clip_product',r*clip(r-c,t)>=-t*abs(r))
            ck('bounded_clip_length',abs(clip(r-c,t))<=t)
# A real finite fixed unit-row design with literal fixed arbitrarily large bad
# response, and exact directional margins. n=4, repeated signed coordinate axes.
n=4;rows=[basis(n,j,s) for j in range(4) for s in (-1,1) for _ in range(4)]
m=len(rows); beta=F(1,m); a0=F(1); p=F(1,4); mu=F(3,8)
nu=min(F(1),a0,(p-beta)*mu);gap=p-2*beta; L=F(1)
h2=4*L*L/gap;K2=4*h2/(a0*a0); cutoff=beta+5*gap/8
xstar=(F(3,5),F(-2,3),F(7,11),F(0))
vecs=[(basis(n,j,s),F(1)) for j in range(4) for s in (-1,1)]
for j,k in itertools.combinations(range(4),2):
    for sj,sk in [(-1,-1),(1,-1),(1,1)]:
        vecs.append((add(scale(F(3,5),basis(n,j,sj)),scale(F(4,5),basis(n,k,sk))),F(1)))
for ii,(v,vnorm) in enumerate(vecs):
    e=scale(F(1+ii%5,3),v);z=add(xstar,e);Z=F(1+ii%5,3)
    ck('physical_error_norm',norm2(e)==Z*Z)
    z2=Z*Z;proj=[dot(a,e) for a in rows]
    badidx=ii%m
    labels=[dot(a,xstar)+(F(10)**(30+ii%8)*(-1 if ii%2 else 1) if j==badidx else 0) for j,a in enumerate(rows)]
    res=[dot(a,z)-b for a,b in zip(rows,labels)]
    good=list(range(m));good.remove(badidx)
    ck('literal_covariance',sum(r*r for r in proj)/m<=z2/n)
    ck('literal_smallball',F(sum(r*r*n>=a0*a0*z2 for r in proj),m)>=p)
    ck('literal_signed_margin',(sum(abs(proj[j]) for j in good)-abs(proj[badidx]))/m>=mu*Z/2)
    for R in [Z, Z/20, Z/100]:
        count=F(sum(r*r*n>h2*R*R for r in res),m)
        if Z<=R:ck('actual_radius_small',count<=beta+gap/4)
        if z2>=K2*R*R:ck('actual_radius_large',count>=beta+gap)
    eta=F(1,16); E=F(0);Et=F(0)
    for rquant in res:
        tau=min(eta,abs(rquant));Et+=tau/m
        subtotal=F(0)
        for a,r in zip(rows,res):
            step=scale(clip(r,tau),a);enew=sub(e,step)
            actual=sub(sub(z,step),xstar)
            ck('physical_update',actual==enew)
            ck('physical_step_cap',norm2(step)<=tau*tau)
            subtotal+=norm2(enew)/m
        ck('actual_conditional_clip_drift',subtotal<=z2-2*tau*mu*Z/2+F(3,2)*tau*tau)
        E+=subtotal/m
    if Z>=eta*2/a0:
        ck('one_quantile_expected_cap',Et>=(p-beta)*eta)
        ck('actual_one_quantile_drift',E<=z2-2*eta*nu*Z/2+F(3,2)*eta*eta)
    ck('actual_always_drift',E<=z2+F(3,2)*eta*eta)
# Exact Bernoulli-tail tester for actual conditional mean endpoints, rational
# conservative sample count (log512<7).
def binomtail(q,D,k,upper):
    a,b=q.numerator,q.denominator
    vals=range(k,D+1) if upper else range(0,k+1)
    return F(sum(math.comb(D,j)*a**j*(b-a)**(D-j) for j in vals),b**D)
for pp,bb in [(F(1,4),F(1,32)),(F(1,2),F(1,10)),(F(7,8),F(1,4)),(F(3,4),F(1,8))]:
    dd=pp-2*bb; qlo=bb+dd/4;qhi=bb+dd;mid=bb+5*dd/8
    bound=F(7)/(2*(3*dd/8)**2);D=(bound.numerator+bound.denominator-1)//bound.denominator
    midD=mid*D;ceil=(midD.numerator+midD.denominator-1)//midD.denominator
    ck('radius_exact_binomial_upper',binomtail(qlo,D,ceil,True)<=F(1,512))
    ck('radius_exact_binomial_lower',binomtail(qhi,D,ceil-1,False)<=F(1,512))
# Physical trust projection and lazy sparse radius scaling, exact Pythagorean cases.
for r in range(1,27):
    R=F(r,5); center=(F(7,3),F(-2,5)); target=add(center,(3*R/5,4*R/5))
    for k in range(1,19):
        raw=add(center,(3*F(k,2)*R/5,4*F(k,2)*R/5))
        v=sub(raw,center);vn=F(k,2)*R
        s=min(F(1),R/vn);projected=add(center,scale(s,v))
        ck('trust_actual_radius',norm2(sub(projected,center))<=R*R)
        ck('trust_actual_nonexpansion',norm2(sub(projected,target))<=norm2(sub(raw,target)))
        # representation by a scalar factor times a physical displacement
        coeff=F(9,7);stored=scale(1/coeff,v);after=scale(s*coeff,stored)
        ck('trust_lazy_actual_projection',add(center,after)==projected)
# All regime potential bounds, exact guard coefficients and actual fourth-moment
# enclosure arithmetic. These are algebraic checks, not stochastic simulations.
for k in range(1,17):
    K=F(k); R=F(3,7)
    for j in range(0,200):
        e=R*F(j,11);W=R*R+16*e**4/(R*R)
        wg=4*R*R+4*e**4/(R*R)
        ck('potential_amgm',W>=8*e*e)
        ck('potential_grow_global',wg<=4*W)
        if e>=R:ck('potential_grow_good',wg<=W/2)
        if e<=K*R:ck('potential_shrink_good',(R*R/4+64*R*R/1024)<=W/2)
        if e>=K*R:
            wb=R*R/4+64*(e+K*R)**4/(R*R)
            ck('potential_shrink_bad',wb<=64*W)
        ck('potential_unconditioned',(1-F(1,512))*W/2+F(64,512)*W<=F(5,8)*W)
for n in [1,2,3,7,9,16,64,1000]:
    for v in range(1,21):
        nu=F(v,20);alpha=nu*nu/(128*n)
        ck('exponential_large_coefficient',1-nu*nu/(64*n)+nu*nu/(256*n)<=1-alpha)
        ck('exponential_small_coefficient',1+3*nu*nu/(128*n)+nu*nu/(256*n)<=1+4*alpha)
        ck('exponential_recurrence_small',(1+4*alpha)*2<=(1-alpha)*2+10*alpha)
        ck('fourth_moment_guard',F(264,32**4)<F(1,1024))
for j in range(1,31):
    # Taylor remainder sum_{k>=3}|t|^k/k! <= |t|² * (|t|/6)/(1-|t|/4)
    t=F(j,480)
    ck('exact_exp_taylor_majorant',F(1,2)+(t/6)/(1-t/4)<=1)
for beta in [F(k,100) for k in range(50)]:
    g=1-2*beta; a=g/8; p=1-2*a; d=p-2*beta
    ck('massart_gap',d==3*g/4 and d>0)
    ck('massart_nu_margin',(p-beta)**2*g*g/3>=a*a)
print(json.dumps({'checks':dict(sorted(C.items())),'total':sum(C.values())},sort_keys=True,indent=2))
