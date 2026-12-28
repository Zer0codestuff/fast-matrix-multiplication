from fractions import Fraction as F
from math import factorial, comb, isqrt
from collections import Counter
import json
C=Counter()
def check(x,k):
    assert x,k
    C[k]+=1
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    c=[F(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): c[i+j]+=x*y
    return c
def scale(a,s):return [x*s for x in a]
def prod(a):
    p=[F(1)]
    for x in a:p=mul(p,[-x,F(1)])
    return p
def ev(p,x):
    v=F(0)
    for a in p[::-1]:v=x*v+a
    return v
def derivative(p):return [i*p[i] for i in range(1,len(p))]
def rem(a,b):
    a=a[:]
    while len(a)>=len(b):
        k=len(a)-len(b);v=a[-1]/b[-1]
        for j,x in enumerate(b):a[k+j]-=v*x
        a.pop()
    return a+[F(0)]*(len(b)-1-len(a))
def solve(A,y):
    a=[row[:]+[v] for row,v in zip(A,y)]
    n=len(y)
    for i in range(n):
        j=next(j for j in range(i,n) if a[j][i]);a[i],a[j]=a[j],a[i]
        t=a[i][i];a[i]=[x/t for x in a[i]]
        for k in range(n):
            if k!=i:
                t=a[k][i];a[k]=[x-t*z for x,z in zip(a[k],a[i])]
    return [r[-1] for r in a]
def det(A):
    a=[row[:] for row in A];v=F(1)
    for i in range(len(a)):
        js=[j for j in range(i,len(a)) if a[j][i]]
        if not js:return F(0)
        j=js[0];a[i],a[j]=a[j],a[i]
        if i!=j:v=-v
        t=a[i][i];v*=t
        for k in range(i+1,len(a)):
            s=a[k][i]/t;a[k]=[x-s*z for x,z in zip(a[k],a[i])]
    return v
def actual_weights(xs,pi):
    P=prod(xs);d=derivative(P)
    r=[ev(pi,x)/ev(d,x) for x in xs]
    assert all(x>0 for x in r) and sum(r)==1
    w=[r0/ev(pi,x)**2 for r0,x in zip(r,xs)]
    return [v/sum(w) for v in w],r
def exact_bank(xs,pi,vals,p):
    m=len(pi)-1
    w,R=actual_weights(xs,pi)
    for j in range(m):check(sum(a*ev(pi,x)*x**j for a,x in zip(w,xs))==0,"actual_orthogonality")
    s=[(-1)**m*(v-ev(p,x))/ev(pi,x) for v,x in zip(vals,xs)]
    check(min(s)>0,"actual_positive_divided_differences")
    N=sum(a*(v-ev(p,x))**2 for a,x,v in zip(w,xs,vals))
    H=[[sum(a*x**(i+j) for a,x in zip(w,xs)) for j in range(m)] for i in range(m)]
    y=[sum(a*x**i*v for a,x,v in zip(w,xs,vals)) for i in range(m)]
    best=solve(H,y)
    E=sum(a*(v-ev(best,x))**2 for a,x,v in zip(w,xs,vals))
    D=sum(R0*s0 for R0,s0 in zip(R,s))
    d=derivative(prod(xs))
    check(D==(-1)**m*sum(v/ev(d,x) for v,x in zip(vals,xs)),"actual_divided_difference_mean")
    check(E>0 and N/E==sum(R0*s0*s0 for R0,s0 in zip(R,s))/D**2,"actual_best_error_ratio")
for m in range(1,7):
    for K in map(F,("1.1","3","10")):
        xs=[F(1)]+[K-F(m-i,100)*(K-1) for i in range(1,m+1)]
        for alpha in (F(1,7),F(1,2),F(5,7)):
            R=[alpha]+[(1-alpha)/m]*m
            pi=[F(0)]
            for i,r in enumerate(R):pi=add(pi,scale(prod(xs[:i]+xs[i+1:]),r))
            check(actual_weights(xs,pi)[1]==R,"actual_barycentric_inverse")
            for q in (1,2,4,7):
                cols=[rem([F(0)]*(j+q)+[F(1)],pi) for j in range(m)]
                p=solve([[cols[j][i] for j in range(m)] for i in range(m)],[F(1)]+[F(0)]*(m-1))
                check(rem([F(0)]*q+p,pi)==[F(1)]+[F(0)]*(m-1),"actual_rational_Ritz_interpolant")
                exact_bank(xs,pi,[x**(-q) for x in xs],p)
    # Half-integer powers exactly at perfect-square true and Ritz labels.
    xs=[F((2*i+2)**2) for i in range(m+1)]
    ts=[F((2*i+3)**2) for i in range(m)]
    pi=prod(ts)
    for q2 in (3,5,7):
        p=[F(0)]
        for i,t in enumerate(ts):
            others=ts[:i]+ts[i+1:]
            den=F(1)
            for x in others:den*=t-x
            p=add(p,scale(prod(others),F(1,(2*i+3)**q2)/den))
        for i,t in enumerate(ts):check(ev(p,t)==F(1,(2*i+3)**q2),"actual_half_integer_Ritz")
        exact_bank(xs,pi,[F(1,(2*i+2)**q2) for i in range(m+1)],p)
# Actual reciprocal change of variables, m independent coordinate derivative.
for m in range(1,8):
    for k in range(1,7):
        c=[F(i+1,i+k+2) for i in range(m+1)]
        w=[F((i+1)*(i+k+1)) for i in range(m+1)]
        w=[v/sum(w) for v in w]
        S=sum(v*a for v,a in zip(w,c));v=[a*b/S for a,b in zip(w,c)]
        J=[[c[i]*(F(i==j)/S-w[i]*(c[j]-c[0])/S**2) for j in range(1,m+1)] for i in range(1,m+1)]
        p=F(1)
        for a in c:p*=a
        check(det(J)==p/S**(m+1),"actual_reciprocal_simplex_Jacobian")
        check(sum(v)==1 and sum(a/b for a,b in zip(v,c))==1/S,"actual_reciprocal_simplex_map")
# Exact conditional monotonicity for integer r; integral of W^j on [1,K].
def Wmom(j,K):return (K**(j+1)-1)/((j+1)*(K-1))
def Ipoly(Z,h,r,K):return sum(F(comb(r,j))*Z**(r-j)*h**j*Wmom(j,K) for j in range(r+1))
def Ipd(Z,h,r,K):return r*sum(F(comb(r-1,j))*Z**(r-1-j)*h**j*Wmom(j+1,K) for j in range(r)) if r else F(0)
for K in map(F,("1.1","2","5","12")):
    for r in range(7):
        for Z in (F(1),(1+K)/2,K):
            for h in (F(0),F(1,3),F(1),F(5)):
                check(Ipd(Z,h,r,K)*Ipoly(1,h,r,K)<=Ipd(1,h,r,K)*Ipoly(Z,h,r,K),"conditional_density_ratio_derivative")
                check((Z+K*h)**r*Ipoly(1,h,r,K)<=(1+K*h)**r*Ipoly(Z,h,r,K),"conditional_replacement_ratio_order")
# Scalar integrals: exact integer and outward half-integer root intervals.
def ipow(x,r):
    r=F(r)
    if r.denominator==1:
        v=x**int(r);return v,v
    assert r.denominator==2
    k=r.numerator//2;bits=384
    t=isqrt((x.numerator<<(2*bits))//x.denominator)
    lo=F(t,1<<bits);hi=F(t+1,1<<bits)
    check(lo*lo<=x<=hi*hi,"exact_square_root_interval")
    return lo*x**k,hi*x**k
def interval_scale(x,a):
    return (a*x[0],a*x[1]) if a>=0 else (a*x[1],a*x[0])
def Zint(m,a,r):
    r=F(r)
    if not a:return F(1,m),F(1,m)
    if r.denominator==1 and r>=0:
        rr=int(r)
        z=sum(F(comb(rr,j))*a**j*F(factorial(j)*factorial(m-1),factorial(j+m)) for j in range(rr+1))
        return z,z
    K=1+a;lo=F(0);hi=F(0)
    for j in range(m):
        e=r+j+1;assert e
        u=ipow(K,e);v=interval_scale((u[0]-1,u[1]-1),F((-1)**j*comb(m-1,j))*K**(m-1-j)/e)
        lo+=v[0];hi+=v[1]
    lo/=a**m;hi/=a**m
    check(0<lo<=hi,"positive_tilt_integral_enclosure")
    return lo,hi
def ratio(a,b):return a[0]/b[1],a[1]/b[0]
for m in (1,2,4,8,16):
    for K in map(F,("1.01","1.5","2","5","20")):
        a=K-1
        for q in map(F,("1","1.5","2","3.5","6","11")):
            r=q-1;Z=Zint(m,a,r)
            if r:
                vl,vh=ratio(Zint(m,a,r-1),Z)
                Xl=a+K*r*(1-vh);Xh=a+K*r*(1-vl)
            else:Xl=Xh=a
            check(Xl>0 and Xh<=a*q+F(1,10**40),"sharp_qK_upper_guard")
            if m==1:
                H=ratio(ipow(K,r),Z)
            else:
                W=Zint(m-1,a,r)
                H=ratio(((m-1)*(W[0]-Z[1]),(m-1)*(W[1]-Z[0])),Z)
            check(K*H[0]<=1+Xh and K*H[1]>=1+Xl,"actual_confluent_normalizer_identity")
            alpha=F(1,max(2,(Xh.numerator+Xh.denominator-1)//Xh.denominator))
            c=1+alpha*a
            Lh=ratio(Zint(m,K/c-1,r),Z)
            hl,hh=Lh[0]/c,Lh[1]/c
            check(0<hl<=hh<1,"positive_physical_confluent_ratio")
            El=(1-alpha)/alpha*(1-hh)**2;Eh=(1-alpha)/alpha*(1-hl)**2
            check(El>=Xl**2/(4096*(1+Xh)),"rigorous_joint_sharp_lower_cells")
            check(Eh<=Xh and Eh<=2*Xh**2/(1+Xl),"rigorous_joint_upper_cells")
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values())},sort_keys=True,indent=2))
