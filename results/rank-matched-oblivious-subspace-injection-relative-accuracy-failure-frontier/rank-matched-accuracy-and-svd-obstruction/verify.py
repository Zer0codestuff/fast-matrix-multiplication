#!/usr/bin/env python3
"""Exact finite algebraic regression fixtures; probability laws remain in the proof."""
from fractions import Fraction as F
import random,json
from collections import Counter
from itertools import product
R=random.Random(134026)
C=Counter()
def eye(n): return [[F(i==j) for j in range(n)] for i in range(n)]
def zeros(m,n): return [[F(0) for _ in range(n)] for _ in range(m)]
def tr(A): return [list(x) for x in zip(*A)]
def mm(A,B):
    return [[sum((x*y for x,y in zip(row,col)),F(0)) for col in zip(*B)] for row in A]
def add(A,B): return [[x+y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sub(A,B): return [[x-y for x,y in zip(a,b)] for a,b in zip(A,B)]
def sc(a,A): return [[a*x for x in row] for row in A]
def dot(x,y): return sum((a*b for a,b in zip(x,y)),F(0))
def mv(A,x): return [dot(row,x) for row in A]
def diag(x): return [[F(a) if i==j else F(0) for j in range(len(x))] for i,a in enumerate(x)]
def out(x,y): return [[a*b for b in y] for a in x]
def fro(A): return sum((dot(row,row) for row in A),F(0))
def inv(A):
    n=len(A); D=[list(a)+b for a,b in zip(A,eye(n))]
    for j in range(n):
        k=next(i for i in range(j,n) if D[i][j])
        D[j],D[k]=D[k],D[j]
        p=D[j][j]; D[j]=[x/p for x in D[j]]
        for k in range(n):
            if k!=j:
                p=D[k][j]
                if p: D[k]=[x-p*y for x,y in zip(D[k],D[j])]
    return [a[n:] for a in D]
def sphere(v):
    s=dot(v,v)
    return [(1-s)/(1+s)] + [2*a/(1+s) for a in v]
def randvec(n): return [F(R.randint(-4,4),R.randint(1,7)) for _ in range(n)]
def orth(n):
    v=randvec(n)
    if not any(v): v[0]=1
    return sub(eye(n),sc(2/dot(v,v),out(v,v)))
def check(name, cond, count=1):
    assert cond,name
    C[name]+=count

# Literal x=e1-w1w Rayleigh identity, also the threshold guard, both r=1 and larger.
for r in range(1,13):
    for j in range(35):
        tau=F(R.randint(1,8),R.randint(1,20))
        pos=[F(R.randint(0,20),R.randint(1,9)) for _ in range(r)]
        v=sphere(randvec(r-1))
        a=F(R.randint(1,4),200*r)
        w1=2*a/(1+a*a); scale=(1-a*a)/(1+a*a)
        w=[w1]+[scale*q for q in v]
        check('rational_unit_hyperplane_normal',dot(w,w)==1)
        x=[F(i==0)-w1*z for i,z in enumerate(w)]
        check('projected_normal_orthogonality',dot(w,x)==0 and dot(x,x)==1-w1*w1)
        D=diag([-tau]+pos); val=dot(x,mv(D,x))
        trp=sum(pos,F(0)); tv=sum((p*z*z for p,z in zip(pos,v)),F(0))
        check('literal_projected_quadratic',val==-tau*(1-w1*w1)**2+w1*w1*(1-w1*w1)*tv)
        if w1*w1<=F(1,100*r) and tv<=4*trp/r and tau>max(F(0),trp-tau)/(8*r*r):
            check('negative_trace_guard',val<0)
        # Also rotate B and the test vector by one exact orthogonal reflection.
        O=orth(r+1)
        check('rotated_rayleigh',dot(mv(O,x),mv(mm(mm(O,D),tr(O)),mv(O,x)))==val)

# Test actual PSD G with beta < alpha, including beta=0 and singular augmented matrix.
for r in range(1,9):
    for b0 in (F(0),F(1,16),F(1,4),F(3,4)):
        alpha=F(3,4)
        for rep in range(16):
            Z=[randvec(3) for _ in range(r+1)]
            G=add(diag([alpha]*r+[b0]),mm(Z,tr(Z)))
            M=[row[:r] for row in G[:r]]
            g=[row[-1] for row in G[:r]]; ty=G[-1][-1]
            z=mv(inv(M),g)
            check('schur_cross_transfer',dot(z,z)<=(ty-b0)/alpha)
            for _ in range(4):
                x=randvec(r)
                check('schur_quadratic',dot(x,g)**2<=(ty-b0)*dot(x,mv(sub(M,sc(b0,eye(r))),x)))
            # actual distinct RHS for coordinate design and dense Gram sketch
            X=[randvec(r) for _ in range(3)]
            Rhs=tr([x+[F(rep+1,j+1)] for j,x in enumerate(X)])
            # A=[I;0], sketched fitted coefficients exact M^-1 Q^T G B.
            normal=mm([row for row in G[:r]],Rhs)
            Xt=mm(inv(M),normal)
            for j in range(3):
                residual=Rhs[-1][j]
                diff=[Xt[i][j]-Rhs[i][j] for i in range(r)]
                check('actual_multi_rhs_fit',diff==[residual*v for v in z])
                check('actual_multi_rhs_residual',dot(diff,diff)+residual**2==residual**2*(1+dot(z,z)))

# Exact rank-one positive addition mixture: use t=q²/8 so all Gram entries rational.
for eps,q in product((F(1,128),F(1,32),F(1,8),F(1,2)),(F(1,4),F(1,2),F(1),F(2))):
    t=q*q/8; alpha=1-eps
    r=(16/t).numerator//(16/t).denominator+1
    p=min(F(1,4),eps/(32*t))
    dh=(eps-p*alpha/r)/(1-p); dt=(eps-p*8*alpha*t)/(1-p)
    check('ls_positive_nonbad_diagonal',dh>=0 and dt>=0)
    check('ls_exact_top_isotropy',alpha+p*alpha/r+(1-p)*dh==1)
    check('ls_exact_tail_isotropy',alpha+p*8*alpha*t+(1-p)*dt==1)
    check('ls_exact_cross_isotropy',(p/2)*(alpha*q)+(p/2)*(-alpha*q)==0)
    for sign in (-1,1):
        xt=F(sign)*alpha*q/(2*alpha)
        check('ls_actual_bad_normal_solution',2*alpha*xt==sign*alpha*q)
        check('ls_actual_strict_failure',1+xt*xt==1+2*t and 1+xt*xt>1+t)
    check('ls_probability_lower',p>=min(F(1),eps/t)/32)

# Literal finite coordinate/signed frame exact means. We do not test Haar concentration
# with this distribution; only isotropic Gram algebra and exact range residual.
for r,d,s in ((1,4,1),(2,5,2),(3,6,2),(2,7,3),(4,8,2)):
    a0=F(119,120); a1=F(169,120); g0=a0*a0
    check('svd_top_gap',a1*a1==g0+1)
    eps=2*(1-g0); p=r*eps/2
    b=F(3,2); tau=F(1,7)
    O=orth(d)
    acc=zeros(r+d,r+d)
    for h in (0,1):
        prob=p if h else 1-p
        T=F(d,s)*(g0+F(h,r)-h*b*b/d)
        check('svd_positive_tail_scale',T>0)
        for j,k,sign in product(range(r),range(d),(-1,1)):
            u=[sign*O[i][k] for i in range(d)]
            V=[[O[i][(k+l+1)%d] for l in range(s)] for i in range(d)]
            v=[F(i==j) for i in range(r)]
            check('actual_tail_frame_pairing',tr(V) and mm(tr(V),V)==eye(s) and all(z==0 for z in mv(tr(V),u)) and dot(u,u)==1)
            top=sub(sc(a0,eye(r)),sc(h*(a0-a1),out(v,v)))
            low=sc(h*b,out(u,v))
            B=[row+[F(0)]*s for row in top] + [a+c for a,c in zip(low,V)]
            G=mm(mm(B,diag([F(1)]*r+[T]*s)),tr(B))
            weight=prob/F(2*r*d)
            acc=add(acc,sc(weight,G))
            check('actual_top_gram', [row[:r] for row in G[:r]]==add(sc(g0,eye(r)),sc(h,out(v,v))))
            check('actual_cross_gram', [row[r:] for row in G[:r]]==sc(h*a1*b,out(v,u)))
            Y=mm(diag([F(1)]*r+[tau]*d),B)
            PY=mm(mm(Y,inv(mm(tr(Y),Y))),tr(Y))
            A=diag([F(1)]*r+[tau]*d)
            residual=fro(sub(A,mm(PY,A)))
            want=(d-s-1)*tau*tau+tau*tau*(a1*a1+b*b)/(a1*a1+tau*tau*b*b) if h else (d-s)*tau*tau
            check('literal_rangefinder_projection_residual',residual==want)
            check('projector_exact_idempotence',mm(PY,PY)==PY and tr(PY)==PY)
    check('literal_complete_isotropic_mixture',acc==eye(r+d), (r+d)**2)

# Exact symbolic guard regimes at realistic dimensions (not materialized).
C1=32
for R0 in (2,4,16,128,1024,32768):
    K=1024*(R0+1)
    t=F(1,K*K)
    r=R0+1; L=max(1,r//2)
    for eps in (t,t/2,t/16):
        g0=1-eps/2; p=r*eps/2
        a1sq=g0+1
        s=(F(100*(r+L),1)/eps**2).__ceil__()
        d=(F(s+1,1)/t).__ceil__()+1
        b2=32*t*d; T=F(d,s)*(g0+F(1,r)-b2/d)
        tsq=1/(1+b2)
        check('large_parameter_bank_width',r+s<r+d and d>=(s+1)/t and 0<p<F(1,2))
        check('large_parameter_isotropy',g0+p/r==1)
        check('large_parameter_tail_guard',32*t<=F(1,4*r) and 32*t*C1*(r+L)<=F(1,4*r) and T>0)
        check('large_parameter_good_injection',g0*(1-eps/8)>=1-eps)
        slack=(g0+F(1,r)-b2/d)*(1-eps/8)-(1-eps)
        defect=(1-eps)*b2/(a1sq-(1-eps))*F(C1*(r+L),d)
        check('large_parameter_bad_complete_square',slack>=defect and defect>=0)
        rr=1-F(s+1,d)+(a1sq+b2)/(d*(a1sq+tsq*b2))
        check('large_parameter_actual_strict_failure',rr>1+t)
        check('large_parameter_failure_probability',p>=eps*K/F(4*1024))
print(json.dumps({'status':'PASS','checks':dict(sorted(C.items())),'total_literal_checks':sum(C.values()),'scope':'Exact finite algebraic identities and parameter guards; analytical Haar concentration is proved separately.'},indent=2,sort_keys=True))
