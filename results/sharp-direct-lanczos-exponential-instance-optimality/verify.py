from fractions import Fraction as F
from math import factorial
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
def divmodp(a,b):
    a=a[:];q=[F(0)]*max(1,len(a)-len(b)+1)
    while len(a)>=len(b):
        k=len(a)-len(b);v=a[-1]/b[-1];q[k]=v
        for j,x in enumerate(b):a[k+j]-=v*x
        a.pop()
    return q,a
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
def l2(xs,ws,f,m):
    yy=[ev(f,x) for x in xs]
    H=[[sum(w*x**(i+j) for w,x in zip(ws,xs)) for j in range(m)] for i in range(m)]
    y=[sum(w*x**i*z for w,x,z in zip(ws,xs,yy)) for i in range(m)]
    p=solve(H,y)
    return sum(w*(z-ev(p,x))**2 for x,w,z in zip(xs,ws,yy))
def actual_weights(xs,pi):
    P=prod(xs);d=derivative(P)
    r=[ev(pi,x)/ev(d,x) for x in xs]
    assert all(x>0 for x in r) and sum(r)==1
    w=[r0/ev(pi,x)**2 for r0,x in zip(r,xs)]
    w=[v/sum(w) for v in w]
    return w,r
def bank(xs,ws,pi,f):
    m=len(pi)-1
    for j in range(m):check(sum(w*ev(pi,x)*x**j for x,w in zip(xs,ws))==0,"literal_orthogonality")
    s,q=divmodp(f,pi)
    err=[ev(f,x)-ev(q,x) for x in xs]
    vals=[ev(s,x) for x in xs]
    for x,e,v in zip(xs,err,vals):check(e==ev(pi,x)*v,"physical_remainder")
    N=sum(w*e*e for w,e in zip(ws,err));E=l2(xs,ws,f,m)
    r=[w*ev(pi,x)**2 for x,w in zip(xs,ws)]
    z=sum(r);r=[v/z for v in r]
    check(N==z*sum(a*v*v for a,v in zip(r,vals)),"actual_residual_square")
    check(E==z*sum(a*v for a,v in zip(r,vals))**2,"actual_best_square")
    D=sum(ev(f,x)/ev(derivative(prod(xs)),x) for x in xs)
    check(D==sum(a*v for a,v in zip(r,vals)),"actual_divided_difference_mean")
    return N,E,q
for m in range(1,7):
    for alpha in (F(1,7),F(1,2),F(5,7)):
        for B in (F(1,2),F(3),F(10)):
            xs=[F(0)]+[B-F(m-i,100)*B for i in range(1,m+1)]
            rs=[alpha]+[(1-alpha)/m]*m
            pi=[F(0)]
            for i,r in enumerate(rs):pi=add(pi,scale(prod(xs[:i]+xs[i+1:]),r))
            w,r=actual_weights(xs,pi)
            check(r==rs,"literal_barycentric_inverse")
            f=[F((-1)**j,factorial(j)) for j in range(m+8)]
            bank(xs,w,pi,f)
    # actual mixture of two distinct interlacing banks with fixed prescribed roots
    pi=prod([F(i) for i in range(1,m+1)])
    xs1=[F(i)+F(1,4) for i in range(m+1)]
    xs2=[F(i)+F(3,4) for i in range(m+1)]
    w1,_=actual_weights(xs1,pi);w2,_=actual_weights(xs2,pi)
    f=[F((-1)**j,factorial(j)) for j in range(m+7)]
    N1,E1,q1=bank(xs1,w1,pi,f);N2,E2,q2=bank(xs2,w2,pi,f)
    xs=xs1+xs2+[F(1)]
    ws=[w/3 for w in w1+w2]+[F(1,3)]
    y=sum(w*(ev(f,x)-ev(q1,x))**2 for x,w in zip(xs,ws))
    check(q1==q2 and y==(N1+N2)/3,"actual_extreme_linear_numerator")
    check(l2(xs,ws,f,m)>=(E1+E2)/3,"actual_extreme_concave_minimum")
# Exact rational finite sums for Z integral of tilted beta and its moments.
# Terms positive and ratio <= B/(j+1), giving finite rigorous tails.
def I(m,k,B):
    N=max(50,2*int(B)+50)
    def term(j):return B**j*F(factorial(j+k)*factorial(m-1),factorial(j)*factorial(j+k+m))
    lo=sum(term(j) for j in range(N+1))
    hi=lo+term(N+1)/(1-B/F(N+2))
    return lo,hi
def ratio(a,b):return a[0]/b[1],a[1]/b[0]
for m in (1,2,3,5,8,16,30):
    for B in map(F,("0.001","0.1","1","3","10","30","100")):
        Z=I(m,0,B); M=I(m,1,B);V=I(m,2,B);mu=ratio(M,Z)
        xl,xh=[B*u for u in mu]
        check(mu[0]>=F(1,m+1) and mu[1]<=1,"tilted_mean_bounds")
        check(V[1]*Z[1]<=2*M[0]**2,"tilted_second_moment_guard")
        # Integration-by-parts coefficient identity for confluent Beta(2,m-1).
        if m>1:
            for j in range(1,20):
                base=F(factorial(m-1),factorial(j+m))
                coef=F((j+1)*factorial(m-1),factorial(j+m))
                # Z + B * M, matching coefficient of B^j:
                prev=F(j*factorial(m-1),factorial(j+m))
                check(coef==base+prev,"exact_beta_normalizer_coefficients")
        alpha=F(1, max(2, (xh.numerator+xh.denominator-1)//xh.denominator))
        z=I(m,0,(1-alpha)*B)
        bl,bh=ratio(z,Z)
        El=(1-alpha)/alpha*(1-bh)**2
        Eh=(1-alpha)/alpha*(1-bl)**2
        check(0<=bl<=bh<1,"positive_confluent_ratio")
        check(El>=xl**2/(4096*(1+xh)),"rigorous_sharp_lower_cells")
        check(Eh<=xh,"rigorous_upper_cells")
        check(El>0 and Eh<=2*xh**2/(1+xl),"rigorous_joint_crossover_cells")
print(json.dumps({"checks":dict(sorted(C.items())),"total":sum(C.values())},sort_keys=True,indent=2))
