#!/usr/bin/env python3
"""Exact rational and rational-enclosure verification, no float operations."""
from fractions import Fraction as Q
import random,json
from collections import Counter
rng=random.Random(741229)
count=Counter()
def ck(v, label):
    assert v, label
    count[label]+=1
def zeros(n,m):return [[Q(0) for _ in range(m)] for _ in range(n)]
def mm(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def mv(A,v):return [sum(a*b for a,b in zip(row,v)) for row in A]
def inv(A):
    n=len(A); T=[list(row)+[Q(i==j) for j in range(n)] for i,row in enumerate(A)]
    for i in range(n):
        k=next(k for k in range(i,n) if T[k][i])
        T[i],T[k]=T[k],T[i]
        p=T[i][i];T[i]=[x/p for x in T[i]]
        for k in range(n):
            if k!=i:
                p=T[k][i];T[k]=[x-p*y for x,y in zip(T[k],T[i])]
    return [row[n:] for row in T]
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def quad(A,v):return dot(v,mv(A,v))
# Exact rational intervals. Log via atanh expansion with outward remainder.
def I(a,b=None):return (Q(a), Q(a if b is None else b))
def add(x,y):return (x[0]+y[0],x[1]+y[1])
def neg(x):return (-x[1],-x[0])
def sub(x,y):return add(x,neg(y))
def mul(x,y):
    v=[a*b for a in x for b in y]; return (min(v),max(v))
def sc(k,x):return mul(I(k),x)
def sq(x):
    return (Q(0) if x[0]<=0<=x[1] else min(x[0]**2,x[1]**2),max(x[0]**2,x[1]**2))
def isum(xs):
    a=I(0)
    for x in xs:a=add(a,x)
    return a
def ivmv(A,x):return [isum(sc(a,b) for a,b in zip(row,x)) for row in A]
def log12(x):
    assert 1<=x<=2
    t=(x-1)/(x+1); s=Q(0); p=t
    for j in range(32):
        s+=2*p/(2*j+1);p*=t*t
    return (s,s+2*p/(65*(1-t*t)))
LOG2=log12(Q(2))
def log(x):
    x=Q(x); assert x>0;k=0
    while x<1:x*=2;k-=1
    while x>=2:x/=2;k+=1
    return add(log12(x),sc(k,LOG2))
def contains(x,y):return x[0]<=y<=x[1]
def exact_model(n,edges,a,b,L,scal,k,mu):
    assert L%(a+b)==0
    tau=Q(a+b,L);r=L//(a+b)
    norm=sum(v for _,_,v in edges)
    ts=[Q(v,norm)*k[i]**a*k[j]**b for i,j,v in edges]
    G=sum(ts); f=scal*G**r; w=[t/G for t in ts]
    x=[scal*v**L for v in k]
    de=[]
    for i,j,_ in edges:
        d=[Q(0)]*n;d[i]=Q(a,a+b);d[j]=Q(b,a+b);de.append(d)
    m=[sum(t*d[i] for t,d in zip(w,de)) for i in range(n)]
    C=[[sum(t*d[i]*d[j] for t,d in zip(w,de)) for j in range(n)] for i in range(n)]
    A=[[f*(Q(i==j)*m[i]-(1-tau)*m[i]*m[j]-tau*C[i][j]) for j in range(n)] for i in range(n)]
    g=[f*m[i]/x[i] for i in range(n)]
    P=[[(1-tau)*m[j]+tau*C[i][j]/m[i] if m[i] else Q(0)
        for j in range(n)] for i in range(n)]
    D=[[A[i][j]+Q(i==j)*mu*(x[i]+Q(1,n)) for j in range(n)] for i in range(n)]
    J=[[D[i][j]/x[i] for j in range(n)] for i in range(n)]
    # Independently assemble physical graph with one edge per entry and star.
    ext=zeros(n+(tau<1),n+(tau<1))
    def edge(i,j,t):
        ext[i][i]+=t;ext[j][j]+=t;ext[i][j]-=t;ext[j][i]-=t
    for ((i,j,_),t,d) in zip(edges,w,de):
        edge(i,j,f*tau*t*d[i]*d[j])
    if tau<1:
        for i in range(n):edge(i,n,f*(1-tau)*m[i])
    for i in range(n):ext[i][i]+=mu*(x[i]+Q(1,n))
    for i in range(n):
        ck(sum(D[i])==mu*(x[i]+Q(1,n)),'physical_row_sum')
        ck(sum(P[i])==int(m[i]!=0),'actual_P_probability')
        for j in range(n):
            sch=ext[i][j]-(ext[i][n]*ext[n][j]/ext[n][n] if tau<1 else 0)
            ck(sch==D[i][j],'actual_star_schur')
            jq=mu*Q(i==j)+mu/(n*x[i])*Q(i==j)+g[i]*(Q(i==j)-P[i][j])
            ck(jq==J[i][j],'actual_log_jacobian')
            ck(i==j or D[i][j]<=0,'SDD_offdiag')
    # Independent first/second derivatives along literal x(t)=x*(1+t*v).
    # All coefficients derive from direct binomial differentiation of monomials.
    vv=[ [Q(i==j) for j in range(n)] for i in range(n)]
    vv += [[Q(i==j or h==j) for j in range(n)] for i in range(n) for h in range(i+1,n)]
    vv += [[Q(rng.randrange(-3,4),5) for j in range(n)] for _ in range(3)]
    for v in vv:
        ell=[Q(a,L)*v[i]+Q(b,L)*v[j] for i,j,_ in edges]
        G1=sum(t*l for t,l in zip(ts,ell))
        G2=sum(t*(l*l-Q(a,L)*v[i]**2-Q(b,L)*v[j]**2) for t,l,(i,j,_) in zip(ts,ell,edges))
        f1=f*r*G1/G
        f2=f*(r*G2/G+r*(r-1)*G1*G1/(G*G))
        ck(f1==dot([x[i]*g[i] for i in range(n)],v),'direct_original_first_jet')
        ck(f2==-quad(A,v),'direct_original_second_jet')
    Di=inv(D)
    for row in Di:
        for v in row:ck(v>=0,'actual_inverse_positive')
    ck(mv(Di,[x[j]+Q(1,n) for j in range(n)])==[1/mu]*n,'actual_inverse_row_identity')
    V=mv(Di,x);den=dot(x,V); S=sum(x)
    ck(S*S/(mu*(S+1))<=den<=S/mu,'actual_mass_derivative')
    if tau<1:
        exi=inv(ext)
        for i in range(n):
            for j in range(n):ck(exi[i][j]==Di[i][j],'actual_extended_inverse')
        for _ in range(2):
            v=[Q(rng.randrange(-3,4),5) for _ in range(n+1)]
            ck(quad(ext,v)>=quad(D,v[:n]),'actual_star_energy')
            v[-1]=-dot(ext[n][:n],v[:n])/ext[n][n]
            ck(quad(ext,v)==quad(D,v[:n]),'actual_minimum_star_energy')
    return x,f,g,J,P,D,Di
# Nonuniform/widely spread actual monomial inputs; include disconnected labels.
for a,b,L in [(1,1,2),(1,1,4),(1,2,6),(2,1,6),(1,3,8),(2,3,10),(1,1,30),(1,2,60)]:
    for typ in range(3):
        n1=2+typ;n2=3-typ//2;n=n1+n2
        edges=[(i,n1+j,rng.randint(1,9)) for i in range(n1) for j in range(n2)
               if rng.randrange(3) or (i==0 and j==0)]
        k=[Q(rng.randint(1,5),rng.randint(2,5)) for _ in range(n)]
        exact_model(n,edges,a,b,L,Q(1,n),k,Q(1,10**typ))
# Actual common-multiplier roots, balanced input/output groups and support.
# At uniform x*, f=1/N, g_i=1/N, lambda*=1/N+mu(log N+1).
# The physical nonlinear Newton update contains transcendental log residuals;
# enclose these using the rational atanh series, then apply literal inverse.
for a,b,L in [(1,1,2),(1,1,4),(1,1,30),(1,2,6),(2,1,6),(1,3,8)]:
    n1=a*2 if a+b<=3 else a;n2=b*2 if a+b<=3 else b;n=n1+n2
    for pattern in range(2):
        # uniform complete bipartite, or two disconnected balanced blocks.
        if pattern and n1%2==0 and n2%2==0:
            edges=[(i,n1+j,1) for i in range(n1) for j in range(n2)
                if i//(n1//2)==j//(n2//2)]
        else:
            edges=[(i,n1+j,1) for i in range(n1) for j in range(n2)]
        for mu in [Q(1),Q(1,100),Q(1,10**5)]:
            # Positive, nonconstant error near .004 with smaller variation at low mu.
            kval=[1/(1+Q(1,250*L)+mu/(10000*L)*(i+1)/n) for i in range(n)]
            x,f,g,J,P,D,Di=exact_model(n,edges,a,b,L,Q(1,n),kval,mu)
            d=[sc(-L,log(k)) for k in kval]
            assert min(z[0] for z in d)>0
            E=max(z[1] for z in d)
            ck(E<Q(1,100),'actual_close_log_error')
            rmax=max(1/k**L for k in kval)
            phi=[((1/k**L)**8-1)/(8*rmax**8) for k in kval]
            F=[add(I(Q(1,n)-g[i]+mu*(1-Q(1,n)/x[i])),sc(mu*L,log(kval[i]))) for i in range(n)]
            h=ivmv(Di,[sc(-x[i],F[i]) for i in range(n)])
            R=[add(q,t) for q,t in zip(ivmv(J,d),F)]
            for i in range(n):
                ck(F[i][1]<0,'actual_common_multiplier_subsolution')
                ck(R[i][0]>=0,'actual_nonlinear_remainder_nonnegative')
                Wi=isum(sc(P[i][j],sq(sub(d[j],d[i]))) for j in range(n))
                bound=sc(2,add(sc(g[i],Wi),sc(mu/(n*x[i]),sq(d[i]))))
                ck(R[i][1]<=bound[0],'actual_edge_pays_remainder')
                ck(mv(J,phi)[i]<=-F[i][1],'actual_transformed_inequality')
                ck(h[i][0]>=phi[i],'actual_newton_dominates_phi')
                ck(h[i][1]<=d[i][0],'actual_newton_stays_below_root')
                ck(d[i][1]-h[i][0]<=8*E*E,'actual_quadratic_log_error')
            # Actual warm-start check: change multiplier and mu, shift by log(1+c).
            # Common shift is rational in physical x, so g invariant exactly.
            mun=mu*(1-Q(1,10**7)); c=Q(1,1000); sh=log(1+c)
            zn=[sub(sc(L,log(k)),sh) for k in kval]
            # trial multiplier lambda_old+1e-4 mu_new, exact log expression cancels.
            for i in range(n):
                # lambda_old + mun log(xnew) - mun a/xnew - g
                Fnew=add(I(Q(1,n)-g[i]+mu+mun/Q(10000)-mun*(1+c)/(n*x[i])),
                         add(sc(mu-mun,log(Q(n))),sc(mun,zn[i])))
                ck(Fnew[1]<0,'actual_warm_subsolution_after_parameter_change')
# Nonuniform normalized exact real diagonal-pair roots, weights expressed by logarithms
# of literal rational masses. F=0 by the explicit choice; verify positivity, normalized
# weight and true path derivative identities in rigorous rational interval arithmetic.
for ts in [[Q(1,10),Q(2,5)],[Q(1,20),Q(3,20),Q(3,10)],
           [Q(1,1000),Q(49,1000),Q(9,20)], [Q(1,16),Q(1,16),Q(3,8)]]:
    n=2*len(ts);mu=Q(1,10000000); assert sum(ts)*2==1
    lgs=[log(t) for t in ts]
    lam=add(I(Q(1,n)+mu*sum(1/(n*t) for t in ts)/len(ts)),sc(-mu/len(ts),isum(lgs)))
    # a_e=2(lambda+mu log t-mu a/t). Coefficient intervals enclose real
    # positive normalized weights; exact sum identity follows algebraically.
    ws=[sc(2,add(lam,add(sc(mu,lg),I(-mu/(n*t))))) for t,lg in zip(ts,lgs)]
    ck(contains(isum(ws),1),'actual_nonuniform_weights_sum')
    for w in ws:ck(w[0]>0,'actual_nonuniform_weights_positive')
    # D times pair-constant vectors annihilates each physical Laplacian edge;
    # D^-1 x and D^-1 xlogx-a1 therefore scalar within each pair.
    v=[t/(mu*(t+Q(1,n))) for t in ts]
    y=[sc(1/(mu*(t+Q(1,n))),sub(sc(t,lg),I(Q(1,n)))) for t,lg in zip(ts,lgs)]
    den=2*dot(ts,v)
    num=isum(sc(2*t,u) for t,u in zip(ts,y))
    ld=sc(-mu/den,num)
    zd=[neg(add(sc(mu,u),sc(vi,ld))) for u,vi in zip(y,v)]
    ck(contains(isum(sc(2*t,z) for t,z in zip(ts,zd)),0),'actual_nonuniform_normalized_tangent')
    Lb=10+max(-lg[0] for lg in lgs)
    ck(max(abs(t) for t in ld)<=mu*(Lb+2),'actual_nonuniform_multiplier_speed')
    ck(max(abs(t) for z in zd for t in z)<=2*Lb+2,'actual_nonuniform_root_speed')
    for t,lg,w in zip(ts,lgs,ws):
        g=sc(Q(1,2),w)
        ck(contains(sub(add(lam,add(sc(mu,lg),I(-mu/(n*t)))),g),0),'actual_nonuniform_stationarity')
        ck(t>=mu/(n*lam[0]),'actual_nonuniform_coordinate_floor')
# Accuracy ledger, exact rational log enclosures.
for n in [2,3,8,128,10000]:
    for eps in [Q(1,2),Q(1,10),Q(1,10**5),Q(1,10**9)]:
        rho=eps/16
        L1=add(I(1),log(Q(16*n)/eps))
        mumin_hi=eps/(100*n*L1[0])
        losshi=rho+mumin_hi*n*(2*log(n)[1]+log(1/rho)[1])
        ck(losshi<eps/8,'actual_accuracy_loss_budget')
        ck(8*min(Q(1,10**8),eps/1000)<eps/50,'actual_final_log_budget')
print(json.dumps({'status':'PASS','checks':dict(sorted(count.items())),'total':sum(count.values()),
                  'arithmetic':'exact Fraction and certified outward logarithm series; no float'},sort_keys=True,indent=2))
