#!/usr/bin/env python3
from fractions import Fraction as Q
import random,json
rng=random.Random(23122515)
out={k:0 for k in ("spectral_hessian_and_cubic_invariance","weighted_slope_product","transposition_root_norm","even_derivative_real","even_derivative_complex","diagonal_pair_cancellation","spd_log_eigen_jet","scalar_h_bounds","scalar_h_lipschitz_subadd","scalar_s_derivative_budget")}

def rr():return Q(rng.randint(-5,5),rng.randint(1,11))
def pos():return Q(rng.randint(1,30),rng.randint(1,13))
def chk(k,e):
    assert e,k
    out[k]+=1
def zeros(n):return [[Q(0) for _ in range(n)] for _ in range(n)]
def eye(n):return [[Q(i==j) for j in range(n)] for i in range(n)]
def diag(d):return [[d[i] if i==j else Q(0) for j in range(len(d))] for i in range(len(d))]
def add(A,B):return [[a+b for a,b in zip(u,v)] for u,v in zip(A,B)]
def sub(A,B):return [[a-b for a,b in zip(u,v)] for u,v in zip(A,B)]
def mul(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def scale(A,t):return [[t*a for a in row] for row in A]
def tr(A):return sum(A[i][i] for i in range(len(A)))
def comm(A,B):return sub(mul(A,B),mul(B,A))
def embed(R,I):
    n=len(R); return [R[i]+[-a for a in I[i]] for i in range(n)]+[I[i]+R[i] for i in range(n)]
def rand_herm(n):
    R=zeros(n);I=zeros(n)
    for i in range(n):
        for j in range(i,n):
            R[i][j]=R[j][i]=rr()
            if i!=j:
                I[i][j]=rr(); I[j][i]=-I[i][j]
    return R,I
def symbasis(n,i,j):
    A=zeros(n);A[i][j]=A[j][i]=Q(1);return A

# Euclidean spectral polynomial G(X)=tr(X^2)+2 tr(X^4)+tr(X)^2 tr(X^2).
# Multivariate exact jet expansion of polynomial trace and trace product.
def multpoly(A,B,target):
    n=len(next(iter(A.values()))); C={}
    for ka,a in A.items():
        for kb,b in B.items():
            kc=tuple(i+j for i,j in zip(ka,kb))
            if all(i<=j for i,j in zip(kc,target)):
                u=mul(a,b); C[kc]=add(C.get(kc,zeros(n)),u)
    return C
def trpoly(A):
    return {k:tr(a) for k,a in A.items()}
def scalpoly(A,B,target):
    C={}
    for ka,a in A.items():
        for kb,b in B.items():
            kc=tuple(i+j for i,j in zip(ka,kb))
            if all(i<=j for i,j in zip(kc,target)): C[kc]=C.get(kc,Q(0))+a*b
    return C
def jet(X,Vs,target):
    n=len(X); m=len(Vs)
    P={(0,)*m:X}
    for j,V in enumerate(Vs):P[tuple(int(k==j) for k in range(m))]=V
    pp=multpoly(P,P,target); p4=multpoly(pp,pp,target)
    p1t=trpoly(P); p2t=trpoly(pp); p4t=trpoly(p4)
    t3=scalpoly(scalpoly(p1t,p1t,target),p2t,target)
    return p2t.get(target,0)+2*p4t.get(target,0)+t3.get(target,0)
for _ in range(90):
    n=3; d=[Q(i+1,2)+rr()/100 for i in range(n)]; D=diag(d)
    fprime=[2*x+8*x**3+2*sum(d)*sum(a*a for a in d)+2*sum(d)**2*x for x in d]
    A=lambda i,j:(fprime[i]-fprime[j])/(d[i]-d[j])
    U=symbasis(n,0,1); V=symbasis(n,0,2); K=zeros(n);K[1][2]=1;K[2][1]=-1
    E=comm(K,D)
    hU=jet(D,[U,U],(1,1));hV=jet(D,[V,V],(1,1))
    cubic=jet(D,[E,U,V],(1,1,1))
    chk("spectral_hessian_and_cubic_invariance",hU==2*A(0,1) and hV==2*A(0,2) and comm(K,U)==scale(V,-1) and comm(K,V)==U and cubic==2*(A(0,2)-A(0,1)))

# Product root norm implication: A,B,C>=beta=L^-2, |A-B|<=3 gap sqrt(ABC).
for _ in range(500):
    L=1+pos();beta=1/L**2
    a,b,c=beta+pos(),beta+pos(),beta+pos()
    gap=2*(L-1)*Q(rng.randint(0,100),100)
    if (a-b)**2<=9*gap*gap*a*b*c:
        chk("weighted_slope_product",a<= (12*L)**2*b*c)
    # transposition norm u satisfying u²<=2A+gap*A*u
    u=pos()
    if u*u<=2*a+gap*a*u:
        chk("transposition_root_norm",u<=4*L*a)

# Even polynomial s(z)=1+c2 z²+c4 z^4, derivative of exact ad action.
# Compare literal insertion of ad_E to component-wise operator divided diff.
def pp(x,c2,c4):return 1+c2*x*x+c4*x**4
def dd(x,y,c2,c4):return c2*(x+y)+c4*(x+y)*(x*x+y*y)
def even_deriv_real(D,E,U,c2,c4):
    a=comm(D,U)
    da=comm(E,U)
    r=comm(D,a); dr=add(comm(E,a),comm(D,da))
    b=comm(D,r);db=add(comm(E,r),comm(D,dr))
    return add(scale(dr,c2),scale(add(comm(E,b),comm(D,db)),c4))
for _ in range(160):
    n=4; d=[rr() for i in range(n)]; D=diag(d)
    E,_=rand_herm(n);U,_=rand_herm(n)
    c2,c4=rr(),rr(); V=even_deriv_real(D,E,U,c2,c4)
    ref=[[sum(dd(d[i]-d[j],d[k]-d[j],c2,c4)*E[i][k]*U[k][j]-dd(d[i]-d[j],d[i]-d[k],c2,c4)*U[i][k]*E[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    chk("even_derivative_real",V==ref)
    diagref=[sum(2*dd(0,d[k]-d[i],c2,c4)*E[i][k]*U[i][k] for k in range(n)) for i in range(n)]
    chk("diagonal_pair_cancellation",diagref==[V[i][i] for i in range(n)] and sum(diagref)==0)
    # Complex counterpart via literal realification ad insertion and exact
    # complex product components at every output.
    Er,Ei=rand_herm(n); Ur,Ui=rand_herm(n)
    Z=even_deriv_real(embed(D,zeros(n)),embed(Er,Ei),embed(Ur,Ui),c2,c4)
    ar=zeros(n);ai=zeros(n)
    for i in range(n):
      for j in range(n):
       for k in range(n):
        a=dd(d[i]-d[j],d[k]-d[j],c2,c4);b=dd(d[i]-d[j],d[i]-d[k],c2,c4)
        ar[i][j]+=a*(Er[i][k]*Ur[k][j]-Ei[i][k]*Ui[k][j])-b*(Ur[i][k]*Er[k][j]-Ui[i][k]*Ei[k][j])
        ai[i][j]+=a*(Er[i][k]*Ui[k][j]+Ei[i][k]*Ur[k][j])-b*(Ur[i][k]*Ei[k][j]+Ui[i][k]*Er[k][j])
    chk("even_derivative_complex",Z==embed(ar,ai))
    dr=[sum(2*dd(0,d[k]-d[i],c2,c4)*(Er[i][k]*Ur[i][k]+Ei[i][k]*Ui[i][k]) for k in range(n)) for i in range(n)]
    chk("diagonal_pair_cancellation",dr==[ar[i][i] for i in range(n)] and sum(dr)==0)

# Actual SPD geodesic log eigenvalue second derivative algebra, using rational
# eigenvalues of P, no evaluation of log needed for coth(log ratio/2).
for _ in range(200):
    n=4; lam=[Q(2**i)+pos()/10000 for i in range(n)]
    U,V=rand_herm(n)
    for i in range(n):
        norms=[U[i][j]**2+V[i][j]**2 for j in range(n)]
        lp=lam[i]*U[i][i]
        lpp=lam[i]*sum(norms)+2*sum(lam[i]*lam[j]*norms[j]/(lam[i]-lam[j]) for j in range(n) if j!=i)
        dpp=lpp/lam[i]-(lp/lam[i])**2
        cmp=sum((lam[i]+lam[j])/(lam[i]-lam[j])*norms[j] for j in range(n) if j!=i)
        chk("spd_log_eigen_jet",dpp==cmp)

# Certified rational log intervals via atanh series. The h formulas at
# x=2 log r are h=log(r)(r²+1)/(r²-1).
def log_bounds(r,N=90):
    if r<1:
        lo,hi=log_bounds(1/r,N); return -hi,-lo
    if r==1:return Q(0),Q(0)
    z=(r-1)/(r+1); p=z
    s=Q(0)
    for j in range(N):
        s+=2*p/(2*j+1);p*=z*z
    return s,s+2*p/((2*N+1)*(1-z*z))
def xh(r):
    if r==1:return (Q(0),Q(0)),(Q(1),Q(1))
    lo,hi=log_bounds(r); c=(r*r+1)/(r*r-1)
    return (2*lo,2*hi),(min(lo*c,hi*c),max(lo*c,hi*c))
def minabs(t):
    return Q(0) if t[0]<=0<=t[1] else min(abs(t[0]),abs(t[1]))
for _ in range(90):
    r=Q(rng.randint(5,20),10); t=Q(rng.randint(5,20),10)
    (xl,xh1),(a,b)=xh(r);(yl,yh),(c,d)=xh(t)
    _,(e,f)=xh(r/t)
    chk("scalar_h_bounds",a>=1 and b<=1+minabs((xl,xh1))/2)
    if r!=t:
        gap_min=minabs((xl-yh,xh1-yl))
        gap_h=max(abs(a-d),abs(b-c))
        chk("scalar_h_lipschitz_subadd",2*gap_h<=gap_min and f<=a+c)
        # h(x-y)<=h(x)+h(y) ensures squared bound after h divided difference;
        # use pure rational inequality hdiff^2 hgap <= 1/4 dx² (h_x+h_y).
        chk("scalar_s_derivative_budget",4*gap_h**2*f<=gap_min**2*(a+c))
print(json.dumps(out,sort_keys=True,indent=2))

