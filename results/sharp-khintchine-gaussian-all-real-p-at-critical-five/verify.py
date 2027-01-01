from fractions import Fraction as Q
from math import comb
from itertools import product
import json

counts={}
def check(label,b):
    if not b: raise AssertionError(label)
    counts[label]=counts.get(label,0)+1
class I:
    def __init__(self,a,b=None):self.a=Q(a);self.b=Q(a if b is None else b);assert self.a<=self.b
    @staticmethod
    def cast(x):return x if isinstance(x,I) else I(x)
    def __add__(a,b):
        b=I.cast(b);return I(a.a+b.a,a.b+b.b)
    __radd__=__add__
    def __neg__(a):return I(-a.b,-a.a)
    def __sub__(a,b):return a+-I.cast(b)
    def __rsub__(a,b):return I.cast(b)+-a
    def __mul__(a,b):
        b=I.cast(b);vals=[a.a*b.a,a.a*b.b,a.b*b.a,a.b*b.b];return I(min(vals),max(vals))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=I.cast(b);assert b.a>0;return a*I(1/b.b,1/b.a)
    def __pow__(a,n):
        if n==0:return I(1)
        if a.a>=0:return I(a.a**n,a.b**n)
        return a*(a**(n-1))
def hor(a,x):
    z=I(0)
    for c in reversed(a):z=z*x+c
    return z
def poly_mul(a,b):
    c=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):c[i+j]+=x*y
    return c
def poly_sub(a,b):
    return [(a[i] if i<len(a) else Q(0))-(b[i] if i<len(b) else Q(0)) for i in range(max(len(a),len(b)))]
def poly_add(a,b):return poly_sub(a,[-x for x in b])
def poly_pow(a,n):
    r=[Q(1)]
    for _ in range(n):r=poly_mul(r,a)
    return r
def deriv(a):return [i*a[i] for i in range(1,len(a))]
def right_log(x):
    assert 1<=x<=2
    z=(x-1)/(x+1); k=14
    ans=2*sum((z**(2*i+1)/Q(2*i+1) for i in range(k)),Q(0))
    return ans+2*z**(2*k+1)/(Q(2*k+1)*(1-z*z))
LOG2=right_log(Q(2))
def log_upper(x):
    assert x>=1
    j=0
    while x>2:x/=2;j+=1
    return j*LOG2+right_log(x)

# Gamma Wallis comparison exact polynomial, shift x>=1/2.
A=[Q(1),-Q(16),Q(128)]; B=[Q(113),Q(240),Q(128)]
wall=poly_sub(poly_mul(poly_mul(B,B),[0,0,0,0,0,1]),poly_mul(poly_mul(A,A),poly_mul([Q(1,4),1,1],[1,3,3,1])))
for i in range(len(wall)):
    c=sum((wall[j]*comb(j,i)*Q(1,2)**(j-i) for j in range(i,len(wall))),Q(0))
    check('wallis_shift_polynomial_coefficients',c>=0)
check('wallis_strict_constant',sum((v*Q(1,2)**j for j,v in enumerate(wall)),Q(0))>0)
# L[u] for p=5 ODE.
mp=[Q(1),0,-Q(1,4),0,Q(1,32)]
up=[Q(1),0,-Q(5,4),Q(1,3),Q(3,40)]
vp=[Q(1),0,-Q(2,3)]
ode=poly_add(poly_add(poly_mul([0,2,-4,2],deriv(deriv(up))),poly_mul([1,6,-6],deriv(up))),poly_mul([0,Q(15,2)],up))
check('spike_ODE_polynomial',ode==[0,0,0,Q(29,40),-Q(13,10),Q(9,16)])
check('spike_ODE_endpoint',Q(29,40)-Q(13,10)*Q(4,5)+Q(9,16)*Q(4,5)**2>0)
check('spike_ODE_decreasing_on_interval',-Q(13,10)+Q(9,8)*Q(4,5)<0)
# Sixth moment bound, Bernstein coefficients of lower degree-4 difference.
six=[Q(1,2),-Q(16,15),Q(15,16),0,-Q(5,16)]
for i in range(5):check('sixth_Bernstein_positive',sum((six[j]*Q(comb(i,j),comb(4,j)) for j in range(i+1)),Q(0))>0)
# D=U-m(1-q), E=U-m^5, a=U(mv-U)/(mv), s=sqrt(q).
dp=poly_sub(up,poly_mul(mp,[1,0,-1])); ep=poly_sub(up,poly_pow(mp,5)); ap=poly_sub(poly_mul(mp,vp),up)
check('D_factored',dp==[0,0,0,Q(1,3),-Q(33,160),0,Q(1,32)])
check('a_numerator_factored',ap==[0,0,Q(1,3),-Q(1,3),Q(59,480),0,-Q(1,48)])
check('E_cancellation',ep[:3]==[0,0,0])
# Small s: (1-5s²/4)(1-s) > s log(18/s³), for all s<=2/25.
s0=Q(2,25)
check('small_s_endpoint', (1-Q(5,4)*s0*s0)*(1-s0)>s0*log_upper(18/s0**3))
check('small_s_monotonic_log',18/s0**3>27)
# Derivative bound for m and constants c0; pi<22/7 implies mu5²/225>1/6.
check('dominant_coefficient_threshold',Q(16,25)>Q(100,157)) 
check('dominant_m_derivative',5*Q(21,25)**5>2)
check('mellin_transfer_constant',Q(128)*6>225*Q(22,7))
check('D_positive_coefficient_bound',Q(1,3)-Q(33,160)*Q(4,5)>0)
check('D_upper_remainder',Q(33,160)>Q(1,32)*Q(4,5)**2)
check('mv_minus_U_positive_tail',Q(59,480)>Q(1,48)*Q(4,5)**2)
check('U_upper_bound',Q(5,4)>Q(1,3)*Q(4,5)+Q(3,40)*Q(4,5)**2)
check('U_lower_bound',1-Q(5,4)*Q(4,5)**2>0)
# Classical Machin identity for pi; alternating arctan interval yields explicit rational bounds.
def atan_interval(x,k=12):
    f=sum(((-1)**j*x**(2*j+1)/Q(2*j+1) for j in range(k)),Q(0));g=f+x**(2*k+1)/Q(2*k+1)
    return I(f,g)
pi=16*atan_interval(Q(1,5))-4*atan_interval(Q(1,239))
check('pi_rational_bounds',pi.a>Q(157,50) and pi.b<Q(22,7))

min_margin=None; accepted=0;splits=0
def cell(a,b,depth=0):
    global min_margin,accepted,splits
    s=I(a,b)
    # factor powers to avoid cancellation
    U=hor(up,s); M=hor(mp,s); V=hor(vp,s)
    D=s**3*hor(dp[3:],s); E=s**3*hor(ep[3:],s)
    aa=U*s**2*hor(ap[2:],s)/(M*V)
    if E.b<=0:
        counts['compact_nonpositive_E']=counts.get('compact_nonpositive_E',0)+1
        accepted+=1;return
    if D.a>0 and aa.a>0:
        ll=log_upper(6/D.a); z=D.a*ll/aa.a
        # lower infimum for all delta>=0 using lower a,D and upper L.
        low=D.a if z<=1 else aa.a/ll*(3*z-1)/(z+1)
        if low>=E.b:
            counts['compact_interval_certificates']=counts.get('compact_interval_certificates',0)+1
            margin=low-E.b
            min_margin=margin if min_margin is None else min(min_margin,margin)
            accepted+=1;return
    if depth>=22:raise AssertionError((a,b,depth))
    splits+=1;m=(a+b)/2;cell(a,m,depth+1);cell(m,b,depth+1)
for j in range(72):
    a=Q(2,25)+Q(j,100);b=a+Q(1,100);cell(a,b)
check('complete_compact_partition',accepted==splits+72)
# Exact scalar identities and weighted moment recurrence on literal finite sign sums.
# Unnormalized total variance V converts (8-8q) M1 into (8 V²-8 Q4) M1.
for n in range(1,7):
    for a in product(range(1,5),repeat=n):
        if tuple(sorted(a))!=a:continue
        vals=[0]
        for x in a:vals=[y+e*x for y in vals for e in (-1,1)]
        M1=sum(abs(z) for z in vals);M3=sum(abs(z)**3 for z in vals);M5=sum(abs(z)**5 for z in vals)
        V=sum(x*x for x in a);Q4=sum(x**4 for x in a)
        D3=D5=0
        for i,x in enumerate(a):
            rv=[0]
            for j,y in enumerate(a):
                if i!=j:rv=[z+e*y for z in rv for e in (-1,1)]
            for z in rv:
                h=max(x*x-z*z,0)
                D3+=2*x*h;D5+=2*x*h*(5*x*x-z*z-4*V)
        check('exact_third_moment_defect',M3==2*V*M1-D3)
        check('exact_fifth_moment_defect',M5==(8*V*V-8*Q4)*M1+D5)
        if 5*max(a)**2<=4*V:check('fifth_nonpositive_defect',M5<=(8*V*V-8*Q4)*M1)
# Output fixed decimal lower enclosure of minimum margin, using integer floor only.
scale=10**14
print(json.dumps({'counts':counts,'total':sum(counts.values()),'compact_initial_cells':72,'compact_splits':splits,'compact_cells':accepted,'minimum_margin_floor_over_1e14':int(min_margin*scale)},sort_keys=True,indent=2))
