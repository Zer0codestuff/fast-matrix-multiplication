#!/usr/bin/env python3
from fractions import Fraction as Q
import random,json
rng=random.Random(23122511)
out={"literal_covariant_ricci":0,"fourier_trace_identity":0,"cubic_polarization":0,"dikin_slope":0,"weighted_good_angles":0,"partition_energy":0,"literal_linear_ode":0,"doubling_young_ledger":0,"full_pinched_constants":0,"exact_envelope_chords":0}
def r(a=-20,b=20): return Q(rng.randint(a,b),rng.randint(1,17))
def pos():return r(1,30)
def check(k,expr):
    assert expr,k
    out[k]+=1

# Literal coordinate Hessians and third derivatives: arbitrary mixed third jet.
for _ in range(500):
    S,Sp,Spp=pos(),r(),pos()
    c=Sp/S
    g,ft,a,frt,ftt,frtt=r(),r(),r(),r(),r(),r()
    Hrr=a; Hrt=frt-c*ft; Htt=ftt+S*Sp*g
    drHtt=frtt+(Sp*Sp+S*Spp)*g+S*Sp*a
    dtHrt=frtt-c*ftt
    T_rtt=(drHtt-2*c*Htt)/S**2
    T_trt=(dtHrt-c*Htt+S*Sp*Hrr)/S**2
    K=-Spp/S
    b=Htt/S**2
    bprime=drHtt/S**2-2*c*b
    check("literal_covariant_ricci", T_rtt==bprime and T_trt-T_rtt==K*g and (T_rtt+2*T_trt)/3==bprime+Q(2,3)*K*g)

# Finite complex Fourier symbols represented as real sin/cos coefficient pairs.
# Twice angular differentiation multiplies frequency j by -j^2, so literal
# mean coefficient of F_tt is zero; test arbitrary profiles and exact scales.
for _ in range(150):
    S,c=pos(),pos()
    fc={j:(r(),r()) for j in range(9)}
    gc={j:(r(),r()) for j in range(9)}
    bc={j:tuple(c*g-Q(j*j)*f/S**2 for g,f in zip(gc[j],fc[j])) for j in fc}
    check("fourier_trace_identity", bc[0][0]==c*gc[0][0] and bc[0][1]==c*gc[0][1])

# A general symmetric cubic evaluated on arbitrary vectors, exact polarization.
for _ in range(300):
    C=[r() for j in range(4)]
    def tr(x,y,z):
        return C[0]*x[0]*y[0]*z[0]+C[1]*(x[0]*y[0]*z[1]+x[0]*y[1]*z[0]+x[1]*y[0]*z[0])+C[2]*(x[0]*y[1]*z[1]+x[1]*y[0]*z[1]+x[1]*y[1]*z[0])+C[3]*x[1]*y[1]*z[1]
    x,y=(r(),r()),(r(),r())
    p=tuple(a+b for a,b in zip(x,y)); m=tuple(a-b for a,b in zip(x,y))
    check("cubic_polarization", 6*tr(x,y,y)==tr(p,p,p)+tr(m,m,m)-2*tr(x,x,x))

# Initial Hessian directional lower under h(t)=(k/(1+tk))^2.
# Its integrated slope exactly k^2/(1+k) on [0,1].
for _ in range(300):
    R=Q(rng.randint(1,100))
    c0=Q(rng.randint(0,100),100)
    k=c0/R+pos()
    h0=k*k
    J=h0/(1+k)
    check("dikin_slope", J >= (c0/R)**2/(1+1/R))

# Weighted good-angle selection requires only coordinatewise nondecreasing
# slopes and total mass growth <= 2. Arbitrary rational weights included.
for _ in range(500):
    m=rng.randint(2,20)
    weights=[pos() for j in range(m)]
    old=[pos() for j in range(m)]
    inc=[pos() for j in range(m)]
    G=sum(w*g for w,g in zip(weights,old))
    raw=sum(w*x for w,x in zip(weights,inc))
    scale=min(Q(1),G/raw)
    new=[g+scale*x for g,x in zip(old,inc)]
    E=sum(w*y for w,y in zip(weights,new))
    good=sum(w*x for w,x,y in zip(weights,old,new) if y<=3*x)
    check("weighted_good_angles", E<=2*G and good>=G/2)

# Partition comparator: arbitrary lengths, alpha masses at most one, selected
# number p = ceil A except A=0. Length Cauchy and e^{-1}>1/3 guard exact.
for _ in range(500):
    m=rng.randint(1,20)
    ell=[pos() for j in range(m)]
    masses=[Q(1)]*(m-1)+[Q(rng.randint(1,100),100)]
    L=sum(ell); A=sum(masses)
    check("partition_energy", m<=1+A and sum(x*x for x in ell)/9 >= L*L/(9*(1+A)))

# Actual rational positive piecewise-affine u satisfying u'+alpha u>=2/3.
# alpha piecewise constant, slopes chosen to support pointwise inequality.
# Compare literal integral against partition-energy analytic lower; no float.
for _ in range(400):
    m=rng.randint(1,10); u=pos()/20
    area=Q(0); L=Q(0); A=Q(0)
    for j in range(m):
        l=pos(); alpha=pos()
        # If one can decrease, cap decrease at half positive starting value
        # and solve slope condition at right endpoint exactly.
        d=(Q(2,3)-alpha*u)/(1+alpha*l)
        if d>=0: d=max(d,Q(2,3)-alpha*u)
        else: d=max(d,-u/(2*l))
        une=u+d*l
        assert min(u,une)>0
        assert d+alpha*min(u,une)>=Q(2,3)
        area+=u*l+d*l*l/2
        u=une; L+=l; A+=alpha*l
    check("literal_linear_ode", area>=L*L/(9*(1+A)))

# Exact square test of L <=216+648 sqrt(L M), then Young's inequality.
for _ in range(500):
    M=pos()*rng.randint(1,100000)
    L=pos()*rng.randint(1,100000)
    if L<=216 or (L-216)**2<=648**2*L*M:
        check("doubling_young_ledger", L<=432+648**2*M and L<=2**19*(1+M))

# Full lower constants, using dimensionless radius R sqrt(K)>=4:
# theta=(R/2)*a0*(R/2-1/sqrt(K)) >= k^2 R^2/(512K).
for _ in range(300):
    s=pos(); K=s*s; k=K*Q(rng.randint(1,100),100); R=Q(rng.randint(4,100))/s
    a0=k*k/(64*K)
    check("full_pinched_constants", R*a0*(R/2-1/s)/2 >= k*k*R*R/(512*K))

# Exact upper envelopes: convex active quadratics, hidden nonconvex-after-shift
# quadratics which never maximize. Verify all chord triples after subtracting
# a0 quadratic, including active-selector changes.
for _ in range(40):
    a0=pos()
    fs=[(a0/2+pos(),r(),r()) for j in range(4)]
    # hidden function <= first on [-2,2] since it shares b,c and smaller a
    fs.append((fs[0][0]-2*a0,fs[0][1],fs[0][2]-1))
    def env(x):
        return max(a*x*x+b*x+c for a,b,c in fs)-a0*x*x/2
    grid=[Q(i,4) for i in range(-8,9)]
    for j in range(len(grid)-2):
        for k in range(j+1,len(grid)-1):
            for l in range(k+1,len(grid)):
                x,y,z=grid[j],grid[k],grid[l]
                check("exact_envelope_chords", (z-x)*env(y)<= (z-y)*env(x)+(y-x)*env(z))
print(json.dumps(out,sort_keys=True,indent=2))

