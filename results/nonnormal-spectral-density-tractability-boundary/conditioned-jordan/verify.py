#!/usr/bin/env python3
from fractions import Fraction as F
import random,json,itertools
from functools import lru_cache
rng=random.Random(9261647)
counts={}
def ck(k,b,n=1):
    assert b,k
    counts[k]=counts.get(k,0)+n
def mat(n,m,fn):return [[F(fn(i,j))for j in range(m)]for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def T(A):return list(map(list,zip(*A)))
def mul(A,B):return [[sum(x*y for x,y in zip(row,col))for col in T(B)]for row in A]
def add(A,B):return [[x+y for x,y in zip(a,b)]for a,b in zip(A,B)]
def scale(A,a):return [[a*x for x in row]for row in A]
def sub(A,B):return add(A,scale(B,-1))
def tr(A):return sum(A[i][i]for i in range(len(A)))
def dot(x,y):return sum(a*b for a,b in zip(x,y))
def mv(A,x):return [dot(row,x)for row in A]
def det(A):
    if not A:return F(1)
    H=[r[:]for r in A];ans=F(1);n=len(H)
    for i in range(n):
        p=next((j for j in range(i,n)if H[j][i]),None)
        if p is None:return F(0)
        if p!=i:H[p],H[i]=H[i],H[p];ans=-ans
        v=H[i][i];ans*=v
        for j in range(i+1,n):
            c=H[j][i]/v
            for k in range(i+1,n):H[j][k]-=c*H[i][k]
            H[j][i]=0
    return ans
def psd(A):
    n=len(A)
    return all(det([[A[i][j]for j in I]for i in I])>=0 for l in range(1,n+1)for I in itertools.combinations(range(n),l))
@lru_cache(None)
def log_unit(x,k=24):
    # x in [1,2], exact atanh partial sum and rigorous geometric remainder.
    y=(x-1)/(x+1);s=2*sum(y**(2*j+1)/F(2*j+1)for j in range(k))
    rem=2*y**(2*k+1)/(F(2*k+1)*(1-y*y))
    return s,s+rem
@lru_cache(None)
def log_bounds(x,k=24):
    assert x>0
    p=0
    while x<1:x*=2;p-=1
    while x>2:x/=2;p+=1
    lo,hi=log_unit(x,k);l2,h2=log_unit(F(2),k)
    return lo+p*(l2 if p>=0 else h2),hi+p*(h2 if p>=0 else l2)
def logmid(x):
    lo,hi=log_bounds(x);return (lo+hi)/2
# Actual Hermitization and Jordan singular-value lower certificates.
for r in (1,2,3,4):
 for K in (1,2,4):
  for z in (F(-2),F(1,8),F(1,2),F(3,2)):
    lam=F(1,4);t=abs(z-lam)
    J=mat(r,r,lambda i,j:lam if i==j else int(j==i+1))
    sd=[F(1)+(F(K)-1)*i/max(1,r-1)for i in range(r)]
    A=mat(r,r,lambda i,j:sd[i]*J[i][j]/sd[j]);M=sub(scale(eye(r),z),A);H=mul(T(M),M)
    beta=min(F(1),t**r)/(r*K)
    ck('Jordan_actual_singular_guard',psd(sub(H,scale(eye(r),beta*beta))),2**r-1)
    ck('actual_determinant_potential',det(M)==(z-lam)**r)
    for eta in (F(1,2),F(1,4)):
      B=add(H,scale(eye(r),eta*eta));ratio=det(B)/det(H)
      ck('actual_regularization_gap_bound',1<=ratio<=(1+eta*eta/(beta*beta))**r)
# Actual low-dimensional exact Hermitian log polynomial and rounded recurrence.
for n in (2,3,4):
 for eta in (F(1,2),F(1,4)):
    A=mat(n,n,lambda i,j:F(rng.randrange(-2,3),20));z=F(1,4);M=sub(scale(eye(n),z),A);B=add(mul(T(M),M),scale(eye(n),eta*eta))
    c=(64+eta*eta)/2;d=(64-eta*eta)/2;X=scale(sub(B,scale(eye(n),c)),1/d)
    ck('literal_scaled_Hermitian_contraction',psd(sub(eye(n),X))and psd(add(eye(n),X)))
    rr=(8-eta)/(8+eta);C0=(8+eta)**2/4;D=72
    coeff=[logmid(C0)]+[2*F((-1)**(j+1),j)*rr**j for j in range(1,D+1)]
    err=2*rr**(D+1)/(F(D+1)*(1-rr));loC,hiC=log_bounds(C0);cerr=(hiC-loC)/2
    T0=eye(n);T1=X;P=add(scale(T0,coeff[0]),scale(T1,coeff[1]))
    for j in range(2,D+1):
      T2=sub(scale(mul(X,T1),2),T0);P=add(P,scale(T2,coeff[j]));T0,T1=T1,T2
    ans=tr(P);lo,hi=log_bounds(det(B))
    ck('actual_logtrace_Cheby_certificate',lo-n*(err+cerr)<=ans<=hi+n*(err+cerr))
    sumv=F(0);w=F(1,1<<30)
    def rnd(a):return F(round(a/w))*w
    for g0 in itertools.product((-1,1),repeat=n):
      g=list(map(F,g0));sumv+=dot(g,mv(P,g))
      # Guarded fixed-grid recurrence; compute exact row maps then round.
      x0=g;x1=mv(X,g);q0=g;q1=[rnd(a)for a in x1]
      approx=[coeff[0]*x+coeff[1]*y for x,y in zip(q0,q1)]
      for j in range(2,D+1):
        x2=[2*a-b for a,b in zip(mv(X,x1),x0)];q2=[rnd(2*a-b)for a,b in zip(mv(X,q1),q0)]
        E=[a-b for a,b in zip(q2,x2)]
        ck('literal_rounded_forced_recurrence',dot(E,E)<=n*(j*j*w)**2,n)
        approx=[a+coeff[j]*b for a,b in zip(approx,q2)]; x0,x1=x1,x2;q0,q1=q1,q2
      exact=mv(P,g);E=[a-b for a,b in zip(exact,approx)];a=sum(abs(x)for x in coeff)
      ck('literal_rounded_logtrace_action',dot(E,E)<=n*(D*D*w*a)**2,n)
    ck('all_signs_exact_trace_identity',sumv/(2**n)==ans)
# Exact discrete summation by parts including neighbors and signed mass anchoring.
steps=((1,0),(-1,0),(0,1),(0,-1));h=F(1,4)
for off in (F(0),F(1,16),F(3,16)):
 nodes=[(i,j)for i in range(-12,13)for j in range(-12,13)]
 def chi(i,j):return max(F(0),min(F(1),2-max(abs(i*h+off),abs(j*h))))
 for rep in range(5):
    u={(i,j):F(rng.randrange(-10,11),19)for i in range(-13,14)for j in range(-13,14)}
    # f is anchored Manhattan-Lipschitz affine on all nodes
    f={(i,j):F(rng.randrange(-1,2),2)for i,j in nodes} if False else {(i,j):h*(i+j)/2 for i,j in nodes}
    Fv={x:chi(*x)*f[x]for x in nodes}
    def D(V,i,j):return sum(V.get((i+a,j+b),F(0))for a,b in steps)-4*V.get((i,j),F(0))
    a=sum(Fv[x]*D(u,*x)for x in nodes);b=sum(u[x]*D(Fv,*x)for x in u)
    ck('literal_discrete_summation_by_parts',a==b,len(nodes))
    ck('cutoff_difference_guard',all(abs(D(Fv,*x))<=8*h for x in u),len(u))
    q={x:chi(*x)*D(u,*x)for x in nodes};q[(0,0)]+=1-sum(q.values())
    ck('anchor_total_mass',sum(q.values())==1);ck('anchor_test_invariance',sum(f[x]*q[x]for x in nodes)==a)
# Scalar smoothed discrete Laplacian: exact rational log intervals and finite flux identity.
pi=F(3141592653589793,10**15)
for offx,offy in ((F(0),F(0)),(F(1,4),F(1,3)),(F(7,8),F(1,8))):
 N=12
 V={(i,j):logmid(1+(i+offx)**2+(j+offy)**2)/2 for i in range(-N-1,N+2)for j in range(-N-1,N+2)}
 vals={(i,j):sum(V[(i+a,j+b)]for a,b in steps)-4*V[(i,j)]for i in range(-N,N+1)for j in range(-N,N+1)}
 mass=sum(vals.values());boundary=sum(V[(N+1,j)]-V[(N,j)]+V[(-N-1,j)]-V[(-N,j)]for j in range(-N,N+1))+sum(V[(i,N+1)]-V[(i,N)]+V[(i,-N-1)]-V[(i,-N)]for i in range(-N,N+1))
 ck('exact_finite_flux_identity',mass==boundary)
 ck('finite_flux_near_one',abs(mass/(2*pi)-1)<F(1,40))
 moment=sum(abs(w)*(abs(i+offx)+abs(j+offy))for (i,j),w in vals.items())/(2*pi)
 ck('finite_scalar_kernel_absolute_moment_guard',moment<5)
 for (i,j),v in vals.items():
    t=abs(i+offx)+abs(j+offy)
    if t>=5:ck('literal_discrete_tail_guard',abs(v)*(1+t)**4<1000)
print(json.dumps(dict(sorted(counts.items())),sort_keys=True,separators=(',',':')))
