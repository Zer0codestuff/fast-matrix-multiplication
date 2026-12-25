#!/usr/bin/env python3
from fractions import Fraction as Q
import random,json
rng=random.Random(23122512)
out={"klein_metric_inverse":0,"klein_christoffels":0,"klein_third_covariant":0,"gradient_absorption":0,"dikin_cone_budget":0,"hyperbolic_visual_ratios":0,"visual_angle_minimum":0,"ray_scalar_guards":0}
def rr():return Q(rng.randint(-9,9),rng.randint(2,20))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def delta(i,j):return int(i==j)
def chk(k,e):
    assert e,k
    out[k]+=1
for n in (2,3,4):
  for _ in range(60):
    x=[rr()/8 for j in range(n)]
    d=1-dot(x,x); assert d>Q(1,2)
    G=[[Q(delta(i,j))/d+x[i]*x[j]/d**2 for j in range(n)] for i in range(n)]
    Gi=[[d*(delta(i,j)-x[i]*x[j]) for j in range(n)] for i in range(n)]
    chk("klein_metric_inverse",all(sum(G[i][k]*Gi[k][j] for k in range(n))==delta(i,j) for i in range(n) for j in range(n)))
    def dG(k,i,j):
      return 2*x[k]*delta(i,j)/d**2+(delta(i,k)*x[j]+x[i]*delta(j,k))/d**2+4*x[k]*x[i]*x[j]/d**3
    Gam=[[[sum(Gi[k][l]*(dG(i,j,l)+dG(j,i,l)-dG(l,i,j)) for l in range(n))/2 for j in range(n)] for i in range(n)] for k in range(n)]
    ell=[u/d for u in x]
    chk("klein_christoffels",all(Gam[k][i][j]==ell[i]*delta(k,j)+ell[j]*delta(k,i) for i in range(n) for j in range(n) for k in range(n)))
    dl=[[Q(delta(i,j))/d+2*x[i]*x[j]/d**2 for j in range(n)] for i in range(n)]
    # arbitrary scalar 3-jet: use symmetric polynomial coefficients
    g=[rr() for i in range(n)]
    M=[[Q(0) for j in range(n)] for i in range(n)]
    C={}
    for i in range(n):
      for j in range(i,n):
        M[i][j]=M[j][i]=rr()
        for k in range(j,n): C[(i,j,k)]=rr()
    def c(i,j,k):return C[tuple(sorted((i,j,k)))]
    H=[[M[i][j]-sum(Gam[k][i][j]*g[k] for k in range(n)) for j in range(n)] for i in range(n)]
    for w in range(n):
      for u in range(n):
        for z in range(n):
          # direct derivative of coordinate Hessian then Christoffel corrections
          T=c(w,u,z)-sum((dl[w][u]*delta(k,z)+dl[w][z]*delta(k,u))*g[k]+Gam[k][u][z]*M[w][k]+Gam[k][w][u]*H[k][z]+Gam[k][w][z]*H[u][k] for k in range(n))
          S=c(w,u,z)-dl[w][u]*g[z]-dl[w][z]*g[u]-ell[u]*M[w][z]-ell[z]*M[w][u]-ell[w]*H[u][z]-ell[u]*H[w][z]-ell[w]*H[u][z]-ell[z]*H[u][w]
          chk("klein_third_covariant",T==S)

# Actual Euclidean gradient choices A=R^T R+I and g=A v with v^T A v<=n.
# Bound ell by L using sum absolute coordinates; check absorption (6) on u.
for _ in range(500):
    n=rng.randint(2,6)
    R=[[rr() for j in range(n)] for i in range(n)]
    A=[[sum(R[k][i]*R[k][j] for k in range(n))+delta(i,j) for j in range(n)] for i in range(n)]
    v=[rr()/100 for j in range(n)]
    g=[dot(a,v) for a in A]
    assert dot(v,g)<=n
    ell=[rr() for j in range(n)]; L=sum(abs(i) for i in ell)
    u=[rr() for j in range(n)]
    Au=dot(u,[dot(a,u) for a in A]); uu=dot(u,u)
    assert dot(g,u)**2<=n*Au
    beta=n*L*L+1
    Hlower=Au-2*dot(ell,u)*dot(g,u)+2*beta*uu
    chk("gradient_absorption",Hlower>=Au/2+2*uu)

# Choose exact rational L with conservative theta square-root scaling.
# a upper <=4 theta/t^2, delta <=1/(4 L sqrt b): verify squared pieces
# and hence H-triangle <=1/2 without computing irrational norms.
for _ in range(400):
    m=rng.randint(1,30); theta=Q(m*m-1); t=Q(rng.randint(1,10**5))
    L=t/(8*m); a=4*theta/t**2
    sb=Q(rng.randint(1,1000)); b=sb*sb
    de=min(Q(1,10),1/(4*L*sb))
    chk("dikin_cone_budget",L*L*a<=Q(1,16) and L*L*de*de*b<=Q(1,16))

# ell=2 log(N), radius log(N), literal rational sinh and cosh via exponent.
for i in range(3,81):
    N=Q(2**i)
    sr=(N-1/N)/2; se=(N*N-1/(N*N))/2
    chk("hyperbolic_visual_ratios",sr/se==1/(N+1/N) and sr/se<=1/N)
    # Pythagorean half-angle chart: min cosh-distance^2 over s when cos>=0.
    for j in range(1,10):
        u=Q(j,11); ca=(1-u*u)/(1+u*u); sa=2*u/(1+u*u)
        ce=(N*N+1/(N*N))/2
        chk("visual_angle_minimum",ce*ce-(se*ca)**2==1+(se*sa)**2)

# Exact scalar ray comparisons under g=-beta/(t+1), a=beta/(t+1)^2.
# b=(t+1)^q+base, b' <=6 sqrt(a)b. Check full weak sign and p bounds.
for _ in range(500):
    m=rng.randint(1,8); theta=Q(m*m); t=Q(rng.randint(1,100))
    g=-theta/(t+1); a=theta/(t+1)**2
    # q<6m permits uniform literal sign and b' bound with room
    q=rng.randint(0,5*m); b=Q(2)*(t+1)**q
    bp=q*b/(t+1)
    chk("ray_scalar_guards",g<0 and g*g==theta*a and -g<=theta/t and bp<=Q(2,3)*g+6*m*b/(t+1))
print(json.dumps(out,sort_keys=True,indent=2))

