from fractions import Fraction as F
from math import factorial, comb, prod
import json
counts={}
def check(k,b):
    if not b: raise AssertionError(k)
    counts[k]=counts.get(k,0)+1
def add(p,q):
    r=[F(0)]*max(len(p),len(q))
    for j,x in enumerate(p):r[j]+=x
    for j,x in enumerate(q):r[j]+=x
    return r
def scale(p,c):return [x*c for x in p]
def ev(p,x):
    r=F(0)
    for a in reversed(p):r=r*x+a
    return r
def inner(p,q,mom):
    return sum(a*b*mom[i+j] for i,a in enumerate(p) for j,b in enumerate(q))
def gs(mom,k):
    bank=[]; h=[]
    for j in range(k+1):
        p=[F(0)]*j+[F(1)]
        for i,q in enumerate(bank):
            p=add(p,scale(q,-inner(p,q,mom)/h[i]))
        v=inner(p,p,mom)
        check("actual_positive_monic_norm",v>0)
        bank.append(p);h.append(v)
    return bank,h
def arc(k):
    return [F(comb(j,j//2),2**j) if j%2==0 else F(0) for j in range(k+1)]
def discrete(xs,ws,k):
    return [sum(w*x**j for x,w in zip(xs,ws)) for j in range(k+1)]
def alpha(p,h,mom):return inner([F(0)]+p,p,mom)/h
def verify_mass(mom,lam,t,k):
    P,h=gs(mom,k)
    upd=[x+t*lam**i for i,x in enumerate(mom)]
    Q,g=gs(upd,k)
    Kpoly=[]; Klam=F(0); Klist=[F(0)]
    for j in range(k+1):
        v=ev(P[j],lam)
        u=t*v/(1+t*Klam)
        actual=add(P[j],scale(Kpoly,-u))
        check("actual_uvarov_monic",actual==Q[j])
        for i in range(j):
            check("actual_modified_orthogonality",inner(actual,P[i],upd)==0)
        check("actual_uvarov_norm",g[j]==h[j]+t*v*v/(1+t*Klam))
        if j>=1:
            check("actual_modified_leading_coefficient",Q[j][-2]==P[j][-2]-u*ev(P[j-1],lam)/h[j-1])
        Kpoly=add(Kpoly,scale(P[j],v/h[j]))
        Klam+=v*v/h[j]; Klist.append(Klam)
        check("actual_reproducing_kernel_value",ev(Kpoly,lam)==Klam)
        check("actual_modified_norm_ratio",g[j]==h[j]*(1+t*Klist[j+1])/(1+t*Klist[j]))
        if j>=1:
            check("actual_beta_squared_mass_formula",g[j]/g[j-1]==h[j]/h[j-1]*(1+t*Klist[j+1])*(1+t*Klist[j-1])/(1+t*Klist[j])**2)
            check("actual_diagonal_mass_formula",alpha(Q[j-1],g[j-1],upd)==(Q[j-1][-2] if j>1 else F(0))-Q[j][-2])
    return P,h,Q,g
for rho in (F(5,4),F(3,2),F(2),F(3)):
    lam=(rho+1/rho)/2
    for t in (F(1,100),F(1,8),F(2)):
        verify_mass(arc(18),lam,t,8)
for n in range(4,12):
    xs=[F(2*i,n-1)-1 for i in range(n)]
    ws=[F(2*i+1,n*n) for i in range(n)]
    for t in (F(1,37),F(3,11)):
        k=n-1
        P,h,Q,g=verify_mass(discrete(xs,ws,2*k+2),F(7,4),t,k)
        for bank,norm,XX,WW in ((P,h,xs,ws),(Q,g,xs+[F(7,4)],ws+[t])):
            Y=[[ev(p,x) for x in XX] for p in bank]
            for i in range(k+1):
                for j in range(k+1):
                    gram=sum(w*z*y for w,z,y in zip(WW,Y[i],Y[j]))
                    check("actual_physical_polynomial_gram",gram==(norm[i] if i==j else 0))
                    mult=sum(w*x*z*y for w,x,z,y in zip(WW,XX,Y[i],Y[j]))
                    if abs(i-j)>1:check("actual_physical_jacobi_tridiagonal",mult==0)
                    elif abs(i-j)==1:check("actual_physical_offdiagonal",mult==norm[max(i,j)])
# Exact perturbation comparison with a known relative Gram bound.
def radical_le(a,b):
    # a <= 2 sqrt(b) for b>=0, a rational.
    return a<=0 or a*a<=4*b
for n in range(4,12):
    xs=[F(2*i,n-1)-1 for i in range(n)]
    ws=[F(1,n)]*n
    m=discrete(xs,ws,2*n)
    P,h=gs(m,n-1)
    for eps in (F(1,100),F(1,8),F(1,4)):
        ws1=[w*(1+eps*((i%3)-1)) for i,w in enumerate(ws)]
        m1=discrete(xs,ws1,2*n)
        Q,g=gs(m1,n-1)
        for j in range(n):
            check("literal_weight_relative_guard",abs(ws1[j]-ws[j])<=eps*ws[j])
            A=1+inner(Q[j],Q[j],m)/g[j]-(4*eps)**2
            check("actual_normalized_poly_stability",radical_le(A,h[j]/g[j]))
            check("actual_alpha_stability",abs(alpha(Q[j],g[j],m1)-alpha(P[j],h[j],m))<=12*eps)
            if j:
                a=g[j]/g[j-1];b=h[j]/h[j-1]
                check("actual_beta_stability",radical_le(a+b-(12*eps)**2,a*b))
# Exact Chebyshev grid quadrature using Newton sums of the actual node polynomial.
T=[[F(1)],[F(0),F(1)]]
for n in range(2,31):T.append(add(scale([F(0)]+T[-1],2),scale(T[-2],-1)))
for n in range(2,31):
    p=scale(T[n],1/T[n][-1])
    sums=[F(n)]
    for k in range(1,2*n):
        if k<=n:
            x=-sum(p[n-i]*sums[k-i] for i in range(1,k))-k*p[n-k]
        else:
            x=-sum(p[n-i]*sums[k-i] for i in range(1,n+1))
        sums.append(x)
        check("actual_cheb_node_newton_moment",x/n==arc(2*n)[k])
# Exact moments of the two actual Gaussian squared-modulus laws.
for beta in (1,2):
    moments=[F(1)]
    for k in range(1,25):moments.append(moments[-1]*(F(2*k-1) if beta==1 else F(k)))
    for k in range(2,25):
        centered=sum((-1)**(k-j)*comb(k,j)*moments[j] for j in range(k+1))
        check("actual_gaussian_centered_moment",abs(centered)<=2*4**k*factorial(k))
        if k%2==0:check("actual_even_moment_positive",centered>0)
# Actual rank-one power scalar identity, all rows form exact 2-dimensional isometry.
v=[(F(1,2),F(1,2)),(F(1,2),F(-1,2)),(F(1,2),F(1,2)),(F(1,2),F(-1,2))]
check("actual_leverage_rows_gram",all(sum(a[i]*a[j] for a in v)==(1 if i==j else 0) for i in range(2) for j in range(2)))
def mul(A,B):return [[sum(A[i][l]*B[l][j] for l in range(2)) for j in range(2)] for i in range(2)]
for a in v:
    gram=[[a[i]*a[j] for j in range(2)] for i in range(2)]
    ell=sum(x*x for x in a);mat=gram
    for k in range(2,15):
        mat=mul(mat,gram)
        check("actual_rankone_matrix_power",mat==[[ell**(k-1)*x for x in row] for row in gram])
# Exact scalar critical-window identities and actual rational convergence to limit.
for rho in (F(3,2), F(2),F(3)):
    q=rho*rho; z0=(rho-1/rho)/2
    def K(j):return 1+sum((rho**i+rho**(-i))**2/2 for i in range(1,j+1))
    def Tval(j):return (rho**j+rho**(-j))/2
    for j in range(1,31):
        check("actual_kernel_geometric_identity",K(j)==j+F(1,2)+q**(j+1)/(2*(q-1))-q**(-j)/(2*(q-1)))
    for N in (10,15,20,25,30):
        n=(q**N).numerator//(q**N).denominator
        for xi in (F(1,10),F(1),F(5),F(20)):
            t=xi/n; u=xi/(2*(q-1))
            for l in (-2,-1,0,1,2):
                j=N+l
                u1=u*q**l
                bet=F(1,4)*(1+t*K(j))*(1+t*K(j-2))/(1+t*K(j-1))**2
                betlim=F(1,4)*(1+u1*q)*(1+u1/q)/(1+u1)**2
                c0=-t*Tval(j)*Tval(j-1)/(1+t*K(j-1))
                c1=-t*Tval(j+1)*Tval(j)/(1+t*K(j))
                al=c0-c1
                allim=z0*(u1*q/(1+u1*q)-u1/(1+u1))
                check("actual_positive_critical_beta_excess",betlim>F(1,4))
                check("actual_critical_diagonal_window",abs(al-allim)<F(1,10))
                check("actual_critical_beta_window",abs(bet-betlim)<F(1,10))

# Literal arbitrary-complex-Hermitian, physical-real Gaussian coordinate correlation.
# Unit eigenbasis V=O * [[c, i*s],[i*s,c]], exact rational O,c,s.
for c,s in ((F(3,5),F(4,5)),(F(5,13),F(12,13))):
    for o,r in ((F(3,5),F(4,5)),(F(5,13),F(12,13))):
        for p,q in ((F(1),F(3)),(F(-2,3),F(7,5)),(F(3,7),F(2,7))):
            a=c*c*p*p+s*s*q*q;b=s*s*p*p+c*c*q*q
            real00=o*o*a+r*r*b;real11=r*r*a+o*o*b;real01=o*r*(a-b)
            check("actual_real_quadratic_trace",real00+real11==p*p+q*q)
            check("actual_real_quadratic_psd",real00>=0 and real11>=0 and real00*real11>=real01*real01)
            check("actual_real_quadratic_norm_guard",real00**2+real11**2+2*real01**2<=max(p*p,q*q)*(p*p+q*q))
            for g,h in ((F(1),F(0)),(F(3,5),F(-2,5)),(F(-3),F(7))):
                x=o*g+r*h;y=-r*g+o*h
                w1=c*c*x*x+s*s*y*y;w2=s*s*x*x+c*c*y*y
                check("actual_correlated_spectral_weights",p*p*w1+q*q*w2==real00*g*g+2*real01*g*h+real11*h*h)
print(json.dumps({"checks":counts,"total":sum(counts.values()),"status":"PASS"},sort_keys=True,indent=2))
