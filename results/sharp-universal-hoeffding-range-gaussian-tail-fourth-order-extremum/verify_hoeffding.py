#!/usr/bin/env python3
"""Exact finite proof controls for the unrestricted Hoeffding-range theorem."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import comb, factorial, isqrt
from hashlib import sha256
import json

C=Counter()
def chk(name, c):
    if not c: raise AssertionError(name)
    C[name]+=1
def fl(x): return x.numerator//x.denominator
def ce(x): return -fl(-x)
def near(x): return fl(x+F(1,2))
def fmt(x): return f"{x.numerator}/{x.denominator}"
def pos(x): return max(0,x)
def dstr(i,d):
    sign="-" if i<0 else ""
    i=abs(i); scale=10**d
    return f"{sign}{i//scale}.{i%scale:0{d}d}"
def decimal_iv(lo,hi,d):
    return [dstr(fl(lo*10**d),d), dstr(ce(hi*10**d),d)]

# Literal arbitrary finite interval laws, including asymmetric interior mass.
grid=[F(-1),F(-2,3),F(0),F(1,3),F(1)]
laws=[]
for counts in product(range(4),repeat=len(grid)):
    denom=sum(counts)
    if not denom: continue
    law=[(z,F(c,denom)) for z,c in zip(grid,counts) if c]
    b=sum(z*w for z,w in law)
    e=1-sum(z*z*w for z,w in law)
    V=sum(w*(z-b)**2 for z,w in law)
    k3=sum(w*(z-b)**3 for z,w in law)
    k4=sum(w*(z-b)**4 for z,w in law)-3*V*V
    chk("law_normalized",sum(w for z,w in law)==1)
    chk("law_variance_deficit",V==1-e-b*b and V>=0)
    chk("law_third_raw_endpoint_error",abs(sum(z**3*w for z,w in law)-b)<=e)
    chk("law_third_centered_endpoint_error",abs(k3+2*b*(1-b*b))<=4*e)
    chk("law_fourth_cumulant_endpoint_error",abs(k4+2)<=32*(e+b*b))
    for j in range(1,7):
        chk("law_even_moment_defect",0<=1-sum(z**(2*j)*w for z,w in law)<=j*e)
        chk("law_odd_moment_defect",abs(sum(z**(2*j+1)*w for z,w in law)-b)<=j*e)
    # Exact cancellation of the third cumulant in q/2 + m/x.
    for t in (F(1,7),F(1,3),F(2,3)):
        l1=V*t+k3*t*t/2+k4*t**3/6
        l2=V+k3*t+k4*t*t/2
        chk("normal_tilt_cumulant_cancellation",(1-l2)/2+l1/t-1==
            -(e+b*b)/2-k4*t*t/12)
    # Literal product of the law with itself; no random draw.
    diff=[(z-z2,w*w2) for z,w in law for z2,w2 in law]
    d2=sum(w*z*z for z,w in diff)
    d3=sum(w*abs(z)**3 for z,w in diff)
    chk("literal_difference_second_moment",d2==2*V)
    chk("literal_difference_third_bound",d3<=2*d2)
    laws.append((law,diff,V))

profiles=0
# Build heterogeneous physical difference banks, with rational product weights.
for j in range(0,len(laws),5):
    idx=[j,(j+137)%len(laws),(j+619)%len(laws)]
    aa=(F(1,3),F(1,2),F(2,3))
    D=[]
    v=F(0); L=F(0)
    for a,z in zip(aa,idx):
        law,diff,V=laws[z]
        D.extend((a*w,p) for w,p in diff)
        v+=a*a*V
        L+=a**3
    if not v: continue
    d2=sum(p*w*w for w,p in D)
    d3=sum(p*abs(w)**3 for w,p in D)
    chk("heterogeneous_difference_second",d2==2*v)
    chk("heterogeneous_difference_third",d3<=4*L)
    for freq in (F(0),F(1,7),F(1,2),F(1),F(3,2),F(3),F(7)):
        # Frequency expressed as |u|/(2*pi). Check literal Jensen terms.
        lhs=sum(p*w*w*pos(1-freq*abs(w))**2 for w,p in D)
        rhs=d2*pos(1-freq*d3/d2)**2
        weak=d2*pos(1-freq*2*L/v)**2
        chk("difference_weight_jensen",lhs>=rhs)
        chk("difference_range_relaxation",rhs>=weak)
        for w,p in D:
            z=freq*abs(w)
            if 0<=z<=1:
                chk("difference_chord_algebra",min(z,1-z)>=z*(1-z))
    profiles+=1

# Concavity curvature of endpoint envelope, algebra on tanh parameter.
for q in range(2,60):
    for p in range(1,q):
        r=F(p,q)
        for b in (F(-1),F(-2,3),F(0),F(2,5),F(1)):
            chk("endpoint_bias_curvature",r*r/(1+b*r)**2 >= r*r/(1+r)**2)

# Exact formal series determine the two envelopes and their deficits.
def mul(a,b,n):
    return [sum((a[j]*b[i-j] for j in range(i+1) if j<len(a) and i-j<len(b)),F(0))
            for i in range(n+1)]
def inv(a,n):
    b=[1/a[0]]
    for i in range(1,n+1):
        b.append(-sum((a[j]*b[i-j] for j in range(1,min(i,len(a)-1)+1)),F(0))/a[0])
    chk("series_inverse",mul(a,b,n)==[F(1)]+[F(0)]*n)
    return b
def log_series(a,n):
    der=[(j+1)*a[j+1] if j+1<len(a) else F(0) for j in range(n)]
    b=mul(der,inv(a,n),n-1)
    return [F(0)]+[b[i-1]/i for i in range(1,n+1)]
N=10
cosh=[F(1,factorial(i)) if i%2==0 else F(0) for i in range(N+1)]
sdiv=[F(1,factorial(i+1)) if i%2==0 else F(0) for i in range(N+1)]
tcoth=mul(cosh,inv(sdiv,N),N)
logs=log_series(sdiv,N)
h3=[logs[i]+tcoth[i]-F(i==0) for i in range(N+1)]
h1=log_series(cosh,N)
d3=[F(i==2,2)-h3[i] for i in range(N+1)]
d1=[F(i==2,2)-h1[i] for i in range(N+1)]
bs=[-tcoth[i+1] for i in range(N)]
chk("free_range_envelope",h3[:7]==[F(0),F(0),F(1,2),F(0),F(-1,36),F(0),F(1,405)])
chk("centered_range_defect",d1[:7]==[F(0),F(0),F(0),F(0),F(1,12),F(0),F(-1,45)])
chk("free_range_defect",d3[:7]==[F(0),F(0),F(0),F(0),F(1,36),F(0),F(-1,405)])
chk("optimal_endpoint_bias_series",bs[:6]==[F(0),F(-1,3),F(0),F(1,45),F(0),F(-2,945)])

for k in (1,3):
    for d in range(1,21):
        for j in range(0,2000,11):
            z=F(j,d)
            chk("scalar_range_square_completion",z-z*z/(12*k)==3*k-(z-6*k)**2/(12*k))
            if z>=36*k:
                chk("scalar_range_large_deficit",z-z*z/(24*k)<=3*k-(z-6*k)**2/(48*k))
    u=F(6*k); w=u*u
    bias_term=F(0) if k==1 else w/9
    log4=w/6-bias_term/2+u-u*u/6
    raw4=log4+F(3*k)**2/2
    chk("sharp_general_range_fourth_order",
        (log4,raw4)==((F(6),F(21,2)) if k==1 else (F(0),F(81,2))))

# Exact rational finite free-midpoint witnesses. Choose a perfect-square n,
# so a and the adjusted physical mean are rational; b* is approximated by
# its Taylor polynomial for these checks only. The proof uses exact b*.
def phase(x):
    m=near(x**3/18)
    n=m*m
    t=x/m
    b0=-t/3+t**3/45
    y0=x*m+n*b0
    s=n+2*near((y0-n)/2)
    tiny=1/x**4
    b=(F(s)-x*m-tiny)/n
    chk("biased_phase_valid_support",n>=1 and (s-n)%2==0 and -n<=s<=n and -1<b<1)
    chk("biased_phase_anchor_error",abs(b-b0)<=(1+tiny)/n)
    chk("biased_phase_actual_strict_lattice",s-2 < x*m+n*b < s)
    chk("biased_phase_actual_surplus",F(s,m)-m*b-x==tiny/m)
    chk("biased_phase_length_scale",abs(n-x**6/324)<=x**3/18+F(1,4))
    return n,m,s,b,tiny/m

phases=sorted({F(p,d) for d in range(1,17) for p in range(4*d,25*d+1,4)}|
              {F(100*d+i,d) for d in (1,3,7,31) for i in (0,1,d-1)}|
              {F(1000*d+i,d) for d in (1,3,7) for i in (0,1,d-1)})
phase_rows=[]
for x in phases:
    n,m,s,b,delta=phase(x)
    if x in (4,8,12,100,1000):
        phase_rows.append({"x":fmt(x),"n":n,"s":s,"b":fmt(b),"delta":fmt(delta)})

# Rational finite witness certificate for Gaussian ratio; no floating point.
def atan_iv(r,N):
    term=r;s=F(0)
    for j in range(N+1):
        s+=term/(2*j+1);term*=-r*r
    t=s+term/(2*N+3)
    return min(s,t),max(s,t)
a,b=atan_iv(F(1,5),45); c,d=atan_iv(F(1,239),20)
piL=16*a-4*d; piH=16*b-4*c
chk("finite_pi_interval",F(314159265358979323846,10**20)<piL<piH<
    F(314159265358979323847,10**20))
def exp_iv(t):
    N=ce(2*t)+120
    term=F(1);ss=term
    for j in range(1,N+1): term*=t/j;ss+=term
    r=t/(N+2)
    chk("finite_exp_geometric_ratio",r<1)
    tail=term*t/(N+1)/(1-r)
    chk("finite_exp_interval_width",tail*10**35<ss)
    return ss,ss+tail
def mills_iv(x):
    N=max(1,min(60,fl(x*x/2)))
    term=F(1);ss=term
    for j in range(1,N+1): term*=-F(2*j-1)/x**2;ss+=term
    tt=ss-term*(2*N+1)/x**2
    lo,hi=min(ss,tt),max(ss,tt)
    chk("finite_mills_interval",0<lo<hi)
    return lo,hi
def sqrt_iv(lo,hi,ds=24):
    sc=10**ds
    l=F(isqrt(fl(lo*sc**2)),sc)
    h=F(isqrt(fl(hi*sc**2))+1,sc)
    chk("finite_square_root_interval",0<l and l*l<=lo<=hi<h*h)
    return l,h
def int_digest(n):
    return sha256(n.to_bytes((n.bit_length()+7)//8,"big")).hexdigest()
def biased_count(n,k,p):
    A,B=p.numerator,p.denominator
    chk("actual_biased_probability",0<A<B)
    Q=B-A
    term=comb(n,k)*A**k*Q**(n-k)
    total=0
    for j in range(k,n+1):
        total+=term
        if j<n:
            num=term*(n-j)*A
            term,rem=divmod(num,(j+1)*Q)
            chk("actual_weighted_integer_binomial_recurrence",rem==0 and term>0)
            if j+1 in (k+1,(n+k)//2,n):
                chk("actual_weighted_binomial_independent_cell",
                    term==comb(n,j+1)*A**(j+1)*Q**(n-j-1))
    chk("actual_weighted_binomial_last_cell",term==A**n)
    den=B**n
    chk("actual_biased_tail_count_range",0<total<den)
    if n<=200:
        chk("actual_weighted_binomial_independent_total",
            total==sum(comb(n,j)*A**j*Q**(n-j) for j in range(k,n+1)))
    return total,den

rows=[]
for x in map(F,(4,5,6,7,8,9,10,11,12,"17/2","41/4")):
    n,m,s,b,delta=phase(x)
    k=(s+n)//2
    p=(1+b)/2
    total,den=biased_count(n,k,p)
    P=F(total,den)
    elo,ehi=exp_iv(x*x); mlo,mhi=mills_iv(x)
    base=P*P*2*x*x
    lo,hi=sqrt_iv(base*piL*elo/(mhi*mhi),base*piH*ehi/(mlo*mlo))
    chk("finite_biased_ratio_enclosure_width",hi-lo<F(1,100))
    fourthL=x**4*(lo-1-9/x**2); fourthH=x**4*(hi-1-9/x**2)
    rows.append({"x":fmt(x),"n":n,"base_bias":fmt(b),"first_strict_value":s,
        "positive_surplus":fmt(delta),"plus_count":k,
        "actual_tail_numerator_bits":total.bit_length(),
        "actual_tail_numerator_sha256":int_digest(total),
        "actual_tail_denominator_sha256":int_digest(den),
        "tail_ratio_interval":decimal_iv(lo,hi,12),
        "x4_residual_interval":decimal_iv(fourthL,fourthH,6)})
rows.sort(key=lambda r:F(r["x"]))
print(json.dumps({"total_exact_checks":sum(C.values()),"checks":dict(sorted(C.items())),
    "literal_interval_laws":len(laws),"heterogeneous_difference_profiles":profiles,
    "biased_phase_thresholds":len(phases),"selected_phase_rows":phase_rows,
    "free_bias_formal_defect_quartic":fmt(d3[4]),
    "centered_formal_defect_quartic":fmt(d1[4]),
    "sharp_free_log4":"0/1","sharp_free_ratio4":"81/2",
    "sharp_centered_log4":"6/1","sharp_centered_ratio4":"21/2",
    "finite_actual_biased_binomial_witnesses":rows,
    "note":"Exact finite scalar-law verification only, not a proof by tests or a practical numerical algorithm."},
    indent=2,sort_keys=True))

