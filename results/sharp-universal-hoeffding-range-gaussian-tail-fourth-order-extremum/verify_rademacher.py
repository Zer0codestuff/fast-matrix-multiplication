#!/usr/bin/env python3
"""Finite exact identity and witness checks for the scalar tail theorem."""
from collections import Counter
from fractions import Fraction as F
from hashlib import sha256
from itertools import product
from math import comb, factorial, isqrt
import json

checks = Counter()

def chk(name, truth):
    if not truth:
        raise AssertionError(name)
    checks[name] += 1

def floor(x):
    return x.numerator // x.denominator

def ceil(x):
    return -floor(-x)

def nearest(x):
    return floor(x + F(1, 2))

def fmt(x):
    x = F(x)
    return f"{x.numerator}/{x.denominator}"

def dec_fixed(i, places):
    sign = "-" if i < 0 else ""
    i = abs(i)
    z = 10 ** places
    return f"{sign}{i//z}.{i%z:0{places}d}"

def lower_dec(x, places):
    return dec_fixed(floor(x * 10**places), places)

def upper_dec(x, places):
    return dec_fixed(ceil(x * 10**places), places)

# Exact two-point centered moments under arbitrary rational biases.
biases = sorted({F(b, d) for d in range(1, 45) for b in range(-d, d+1)})
for b in biases:
    for a in (F(0), F(1, 7), F(1, 3), F(1), F(9, 4)):
        law = [((1+b)/2, a*(1-b)), ((1-b)/2, a*(-1-b))]
        chk("tilted_probability", sum(w for w, z in law) == 1)
        chk("tilted_center", sum(w*z for w, z in law) == 0)
        chk("tilted_variance", sum(w*z**2 for w,z in law) == a*a*(1-b*b))
        chk("tilted_signed_third", sum(w*z**3 for w,z in law) ==
            -2*a**3*b*(1-b*b))
        chk("tilted_absolute_third", sum(w*abs(z)**3 for w,z in law) == 
            a**3*(1-b**4))
        chk("tilted_fourth", sum(w*z**4 for w,z in law) ==
            a**4*(1-b*b)*(1+3*b*b))

# Convex hinge/Jensen with the exact square-coefficient weights used in (12).
def pos(x):
    return max(0, x)

hinge_profiles = 0
for length in range(1, 6):
    for rr in product(range(5), repeat=length):
        sq = sum(r*r for r in rr)
        if not sq:
            continue
        ww = [F(r*r, sq) for r in rr]
        chk("square_weights", sum(ww) == 1)
        # Exact weighted Cauchy–Schwarz for normalized coefficients.
        chk("weighted_cauchy", sum(r**3 for r in rr)**2 <=
            sq * sum(r**4 for r in rr))
        for t in (F(0), F(1,8), F(1,4), F(1,2), F(3,4), F(1), F(3,2), F(3)):
            zz = [t*r for r in rr]
            lhs = sum(w*pos(1-z)**2 for w,z in zip(ww,zz))
            rhs = pos(1-sum(w*z for w,z in zip(ww,zz)))**2
            chk("weighted_positive_part_jensen", lhs >= rhs)
            for z in zz:
                if 0 <= z <= 1:
                    chk("sine_chord_algebra", min(z, 1-z) >= z*(1-z))
        hinge_profiles += 1

# Pure exact quadratic deficit controls.
for d in range(1, 18):
    for i in range(-20*d, 150*d+1, 7):
        z = F(i, d)
        chk("quadratic_complete_square", z-z*z/12 == 3-(z-6)**2/12)
        if z >= 36:
            chk("large_argument_deficit", z-z*z/24 <= 3-(z-6)**2/48)
for d in range(1, 11):
    for i in range(0, 100):
        u = F(i, d)
        for k in (0, 1, 2, 19, 100):
            w = u*u + F(k,d)
            chk("weighted_moment_deficit",
                3-u+w/12 == ((u-6)**2+w-u*u)/12)

# Formal power-series arithmetic over the rationals. Coefficients are literal.
def mul(a, b, n):
    return [sum((a[j]*b[i-j] for j in range(i+1)
                 if j<len(a) and i-j<len(b)), F(0)) for i in range(n+1)]

def invert(a, n):
    assert a[0]
    b = [1/a[0]]
    for i in range(1, n+1):
        b.append(-sum((a[j]*b[i-j] for j in range(1, min(i, len(a)-1)+1)),
                      F(0)) / a[0])
    chk("formal_series_inverse", mul(a,b,n) == [F(1)] + [F(0)]*n)
    return b

N = 10
cosh = [F(1,factorial(i)) if i%2==0 else F(0) for i in range(N+1)]
sinh = [F(1,factorial(i)) if i%2 else F(0) for i in range(N+1)]
tanh = mul(sinh, invert(cosh,N), N)
chk("tanh_coefficients", tanh[:8] ==
    [F(0),F(1),F(0),F(-1,3),F(0),F(2,15),F(0),F(-17,315)])
defect = [F(0)] + [(F(i==2)-tanh[i-1])/i for i in range(1,N+1)]
chk("logcosh_defect_coefficients", defect[:9] ==
    [F(0),F(0),F(0),F(0),F(1,12),F(0),F(-1,45),F(0),F(17,2520)])
exp_div = [F((-1)**i, factorial(i+1)) for i in range(N+1)]
bern = invert(exp_div, N)
chk("geometric_majorant_coefficients", bern[:7] ==
    [F(1),F(1,2),F(1,12),F(0),F(-1,720),F(0),F(1,30240)])
mills_c = [F((-1)**i * factorial(2*i), 2**i*factorial(i)) for i in range(8)]
chk("mills_coefficients", mills_c ==
    list(map(F, [1,-1,3,-15,105,-945,10395,-135135])))
# At x^3 L = 6 and x^6 M4 = 36 the log and raw fourth-order
# coefficients are recovered with exact arithmetic, not curve fitting.
u, w = F(6), F(36)
log4 = w/6 + u - u*u/6
raw4 = log4 + F(3)**2/2
chk("sharp_fourth_order_coefficients", (log4, raw4) == (F(6),F(21,2)))

# The all-real phase proof, on exact rational test thresholds.
def phase(x):
    x = F(x)
    assert x >= 4
    jstar = x**4/12
    ell = nearest(4*jstar/x**2)
    j0 = nearest(ell*x**2/4)
    e = 4*F(j0)/x**2 - ell
    chk("phase_anchor_distance", abs(j0-jstar) <= x*x/8+F(1,2))
    chk("phase_slope_distance", abs(e) <= 2/x**2)
    z0 = 2*F(j0*j0)/x**2
    q = floor(z0)+1
    end = ceil(x)
    chk("phase_total_increase", e*end+2*F(end*end)/x**2 > 1)
    prev = z0
    chosen = None
    for k in range(1,end+1):
        z = z0+e*k+2*F(k*k)/x**2
        chk("phase_positive_bounded_increment", 0 <= z-prev <= 5/x)
        if z>q:
            chosen=(k,z)
            chk("phase_first_strict_crossing", prev <= q < z)
            break
        prev=z
    chk("phase_existence", chosen is not None)
    k,z=chosen
    j=j0+k
    s=2*j
    n=2*(q+ell*k)
    r=F(s*s)/x**2-n
    chk("phase_integer_lift_identity", 2*F(j*j)/x**2 == z+ell*k)
    chk("phase_strict_surplus", r == 2*(z-q) and 0<r<=10/x)
    chk("phase_parity_and_bounds", n%2==0 and s%2==0 and 0<s<=n)
    chk("phase_length_scale", abs(F(n)-x**6/36) <= x**4+5*x**2)
    chk("phase_first_physical_lattice_point", (s-2)**2 <= x*x*n < s*s)
    # This is the exact squared rational inequality corresponding to
    # Delta <= x*r/(2*n), obtained by rationalizing sqrt(1+r/n)-1.
    chk("phase_rationalized_surplus_bound",
        F(s*s,n) <= (x+x*r/(2*n))**2)
    return n,s,r

phase_x=sorted({F(p,d) for d in range(1,18)
                for p in range(4*d,22*d+1,3)} |
               {F(100*d+i,d) for d in (1,7,17,31,97)
                                  for i in (0,1,d//2,d-1)} |
               {F(1000*d+i,d) for d in (1,7,31)
                                  for i in (0,1,d-1)})
phase_rows=[]
phase_max=F(0)
for x in phase_x:
    n,s,r=phase(x)
    phase_max=max(phase_max,x*r)
    if x.denominator==1 and x in (4,8,12,16,20,100,1000):
        phase_rows.append({"x":fmt(x),"n":n,"s":s,"r":fmt(r)})

# Finite Gaussian comparison certificates for actual integer binomial
# witness counts only. There is deliberately no sampling, frequency
# computation, transcendental floating point, or general tail algorithm.
def atan_bounds(r,n):
    t = r
    total=F(0)
    for k in range(n+1):
        total += t/(2*k+1)
        t *= -r*r
    nxt=total+t/(2*n+3)
    return min(total,nxt),max(total,nxt)

# Machin identity: atan(1/5) doubled twice, then subtract atan(1/239).
def tanadd(a,b):
    return (a+b)/(1-a*b)
quad=tanadd(tanadd(F(1,5),F(1,5)),tanadd(F(1,5),F(1,5)))
chk("machin_exact_tangent_identity",tanadd(quad,-F(1,239))==1)
a,b=atan_bounds(F(1,5),45)
c,d=atan_bounds(F(1,239),20)
pi_lo=16*a-4*d
pi_hi=16*b-4*c
chk("machin_pi_bracket", F(314159265358979323846,10**20) < pi_lo < pi_hi <
    F(314159265358979323847,10**20))

def exp_bounds(t):
    N=ceil(2*t)+120
    term=F(1); total=term
    for j in range(1,N+1):
        term=term*t/j
        total+=term
    ratio=t/(N+2)
    chk("finite_exponential_remainder_ratio", 0<=ratio<1)
    tail=term*t/(N+1)/(1-ratio)
    # Relative width of the exact rational enclosure.
    chk("finite_exponential_interval_width", tail*10**35<total)
    return total,total+tail

def mills_bounds(x):
    N=max(1,min(60,floor(x*x/2)))
    term=F(1); total=term
    for j in range(1,N+1):
        term=-term*(2*j-1)/x**2
        total+=term
    nxt=total-term*(2*N+1)/x**2
    lo,hi=min(total,nxt),max(total,nxt)
    chk("finite_mills_positive_bracket",0<lo<hi)
    return lo,hi

def count_binomial_tail(n,k):
    curr=comb(n,k)
    total=0
    for i in range(k,n+1):
        total+=curr
        if i<n:
            prod=curr*(n-i)
            curr,rem=divmod(prod,i+1)
            chk("literal_binomial_count_recurrence",rem==0 and curr>0)
            if i+1 in (k+1,(n+k)//2,n):
                chk("independent_binomial_count",curr==comb(n,i+1))
    chk("literal_binomial_last_cell",curr==1)
    chk("literal_binomial_total_range",0<total<2**(n-1))
    if n<=200:
        chk("independent_binomial_full_sum",total==sum(comb(n,j) for j in range(k,n+1)))
    return total

def bracket_root(zlo,zhi,digs=24):
    sc=10**digs
    lo=F(isqrt(floor(zlo*sc**2)),sc)
    hi=F(isqrt(floor(zhi*sc**2))+1,sc)
    chk("finite_positive_sqrt_bracket",0<lo and lo*lo<=zlo<=zhi<hi*hi)
    return lo,hi

witness_rows=[]
for x in map(F,(4,5,6,7,8,9,10,11,12,"17/2","41/4")):
    n,s,r=phase(x)
    k=(n+s)//2
    count=count_binomial_tail(n,k)
    prob=F(count,2**n)
    elo,ehi=exp_bounds(x*x)
    mlo,mhi=mills_bounds(x)
    # If M denotes the exact Mills expansion factor, Gaussian tail =
    # e^(-x*x/2) M / (sqrt(2*pi)*x). Squaring eliminates irrational roots.
    base=prob*prob*2*x*x
    zlo=base*pi_lo*elo/(mhi*mhi)
    zhi=base*pi_hi*ehi/(mlo*mlo)
    lo,hi=bracket_root(zlo,zhi)
    chk("ratio_interval_width",hi-lo < F(1,100))
    fourthlo=x**4*(lo-1-3/x**2)
    fourthhi=x**4*(hi-1-3/x**2)
    # A finite coarse regression, not a purported error bound in the theorem.
    chk("finite_fourth_residual_not_grossly_wrong",-50<fourthlo<fourthhi<50)
    witness_rows.append({
        "x":fmt(x),"n":n,"first_unnormalized_strict_value":s,"plus_count":k,
        "phase_residual":fmt(r),"tail_numerator_bits":count.bit_length(),
        "tail_numerator_sha256":sha256(count.to_bytes((count.bit_length()+7)//8,"big")).hexdigest(),
        "tail_ratio_interval":[lower_dec(lo,12),upper_dec(hi,12)],
        "x4_residual_interval":[lower_dec(fourthlo,6),upper_dec(fourthhi,6)],
    })
witness_rows.sort(key=lambda d:F(d["x"]))

print(json.dumps({
    "checks":dict(sorted(checks.items())),
    "total_exact_checks":sum(checks.values()),
    "biases":len(biases),"hinge_profiles":hinge_profiles,
    "phase_thresholds":len(phase_x),
    "phase_max_exact_x_times_r":fmt(phase_max),
    "selected_phase_rows":phase_rows,
    "formal_log_fourth_coefficient":fmt(log4),
    "formal_ratio_fourth_coefficient":fmt(raw4),
    "finite_actual_binomial_witnesses":witness_rows,
    "note":"Finite exact proof controls only; no numerical performance claim or proof by experiments."
}, indent=2, sort_keys=True))

