#!/usr/bin/env python3
import itertools as it,json,random
import sympy as sp
from collections import Counter
Q=sp.Rational
rng=random.Random(1844)
ct=Counter()
def check(test,label):
    assert bool(test),label
    ct[label]+=1
def signs(A,x):
    z=sp.Symbol('z'); c=sp.Poly(A.charpoly(z).as_expr().subs(z,z+x),z).all_coeffs()
    s=[sp.sign(a) for a in c if a!=0]
    return sum(a!=b for a,b in zip(s,s[1:]))
def count(A,a,b):return signs(A,a)-signs(A,b)
def norm2(A):return sp.trace(A.T*A)
def proj(X):
    if X.cols==0:return sp.zeros(X.rows)
    W=sp.Matrix.hstack(*X.columnspace())
    return W*(W.T*W).inv()*W.T
def check_psd(A,label):
    for r in range(1,A.rows+1):
        for ix in it.combinations(range(A.rows),r):check(A.extract(ix,ix).det()>=0,label)
def rot(n,i,j,a,b):
    P=sp.eye(n);P[i,i]=P[j,j]=a;P[i,j]=-b;P[j,i]=b;return P
def orth(n):
    U=sp.eye(n)
    for i,j in it.combinations(range(n),2):
        a,b=rng.choice([(Q(3,5),Q(4,5)),(Q(5,13),Q(12,13)),(Q(0),Q(1)),(Q(1),Q(0))]);U=U*rot(n,i,j,a,b)
    return U
# Actual rank-one interval-count interlacing in noncommuting rational weighted frames.
for d in (2,3,4):
    for trial in range(6):
        V=sp.Matrix(d,d,[rng.randrange(-2,4) for _ in range(d*d)])
        t=[Q(1)+Q(rng.randrange(9),64) for _ in range(d)];M=V*sp.diag(*t)*V.T
        check_psd(M,'actual_weighted_psd_minors')
        for i in range(d):
            v=V[:,i];step=Q(rng.choice([1,2,3,4]),64);N=M+step*v*v.T
            check(N-M==step*v*v.T,'actual_rank_one_weight_change')
            points=sorted(set([Q(0),Q(1,8),Q(1),Q(3),Q(8),Q(16),Q(32),Q(64)]))
            mcount=[signs(M,x) for x in points];ncount=[signs(N,x) for x in points]
            for a,b in zip(mcount,ncount):check(0<=b-a<=1,'actual_one_sided_interlacing')
            for l,h in it.combinations(range(len(points)),2):
                c0=mcount[l]-mcount[h];c1=ncount[l]-ncount[h]
                check(abs(c0-c1)<=1,'actual_interval_interlacing')
                check(c0-1<=c1 and c1-1<=c0,'actual_resample_factorial_guard')
        g=[Q(1)+Q(int((x-1)*32),32) for x in t];Ng=V*sp.diag(*g)*V.T
        check_psd(M-Ng,'actual_dyadic_upper_order')
        check_psd(Ng-(1-Q(1,32))*M,'actual_dyadic_lower_order')
# Exact integral of count differences for rational-spectrum, often noncommuting, 2x2 endpoints.
# For s=(p^2-1)/(4p), sqrt(1+4s^2)=(p^2+1)/(2p).
for p in (Q(2),Q(3),Q(5,2),Q(7,3),Q(9,8)):
    s=(p*p-1)/(4*p);v=sp.Matrix([1,1]);M=sp.diag(2,1);N=M+s*v*v.T
    e0=[Q(1),Q(2)];disc=(p*p+1)/(2*p);e1=[(3+2*s-disc)/2,(3+2*s+disc)/2]
    z=sp.Symbol('z');check(sp.expand(N.charpoly(z).as_expr()-sp.prod(z-e for e in e1))==0,'actual_rational_secular_endpoints')
    for a,b in it.combinations([Q(0),Q(1,2),Q(1),Q(5,4),Q(3,2),Q(7,4),Q(2),Q(5,2),Q(3),Q(5)],2):
        phi=lambda x:max(Q(0),min(x-a,b-a));delta=sum(map(phi,e1))-sum(map(phi,e0))
        check(0<=delta<=b-a,'actual_integrated_spectral_count')
# Literal commuting continuous independent interval occupancies, factorial moments.
for d in range(2,8):
    for tau in [Q(1,8),Q(1,16),Q(1,32)]:
        lam=[Q(rng.randrange(1,9),4) for _ in range(d)]
        for a,b in [(Q(1,4),Q(3,8)),(Q(1),Q(6,5)),(Q(1),Q(9,8)),(Q(3,2),Q(2)),(Q(1,16),Q(5))]:
            probs=[max(Q(0),min((1+tau)*u,b)-max(u,a))/(tau*u) for u in lam]
            check(all(0<=p<=1 for p in probs),'actual_scalar_interval_probabilities')
            EN=sum(probs);EN2=sum(p*q for i,p in enumerate(probs) for j,q in enumerate(probs) if i!=j)
            bound=d*(1+tau)*(b-a)/(a*tau)
            check(EN<=bound,'actual_commuting_wegner');check(EN2<=bound**2,'actual_commuting_minami')
# Gram equality, pullback quality against arbitrary rational competitors, movement distortion.
for d in (2,3,4,5):
    for trial in range(6):
        F=sp.diag(*[Q(64+rng.randrange(4),64) for _ in range(d)]);T=F.inv();U=orth(d);V=orth(d)
        Y=sp.diag(*list(range(d,0,-1)))*U.T;A=Y*T;C=A.T*A;G=F*C*F;GG=A*F**2*A.T
        check(G.charpoly().all_coeffs()==GG.charpoly().all_coeffs(),'actual_congruent_gram_equal_spectra')
        check(G==U*sp.diag(*[j*j for j in range(d,0,-1)])*U.T,'actual_designed_top_covariance')
        kap=max(F.diagonal())**2/min(F.diagonal())**2
        for k in range(1,d):
            X=U[:,:k];Z=V[:,:k];P=X*X.T;R=Z*Z.T;Pp=proj(T*X);Rp=proj(T*Z)
            check(Pp*Pp==Pp and sp.trace(Pp)==k,'actual_rank_k_pullback')
            E=A-A*F*P*T;loss=norm2(A*(sp.eye(d)-Pp));opt=norm2(Y*(sp.eye(d)-P))
            check(loss<=norm2(E),'actual_projection_best_on_row_space')
            check(norm2(E)<=max(T.diagonal())**2*opt,'actual_pullback_error')
            check(opt<=norm2((A-A*R)*F),'actual_transformed_optimal_comparator')
            check(loss<=kap*norm2(A*(sp.eye(d)-R)),'actual_relative_competitor_bound')
            check(norm2(Pp-Rp)<=kap*norm2(P-R),'actual_projector_distortion')
        # A rank-one row replacement has Gram change of rank at most two, also after a true row sketch.
        S=sp.Matrix(max(1,d-1),d,[rng.randrange(-2,3) for _ in range(max(1,d-1)*d)])
        a=sp.zeros(d,1);a[trial%d]=1;row=sp.Matrix(1,d,[rng.randrange(-1,3) for _ in range(d)]);E=a*row
        Y0=S*A;Y1=S*(A+E);De=S*E
        change=Y1.T*Y1-Y0.T*Y0
        check(change==Y0.T*De+De.T*Y1,'actual_sketch_rank_update_identity')
        check(change.rank()<=2 and (F*change*F).rank()==change.rank(),'actual_signed_congruence_rank')
# Deficient exact optimum padding preserving old subspace; actual rank residual controls.
for d in (3,4,5,6):
    for k in range(2,d):
        for h in range(1,k):
            U=orth(d);V=orth(d);P=proj(U[:,:k]);W=V[:,:h];H=proj(W);C=P;B=H
            N=(W.T*U[:,:k]).nullspace();assert len(N)>=k-h
            X=U[:,:k]*sp.Matrix.hstack(*N[:k-h]);R=H+proj(X)
            check(R*R==R and sp.trace(R)==k and R*H==H,'actual_deficient_padding')
            check(norm2(R-P)==2*sp.trace(H*(sp.eye(d)-P)),'actual_deficient_movement_identity')
            check(sp.trace(H*(sp.eye(d)-P))<=( (sp.eye(d)-P)*B).rank(),'actual_deficient_rank_mass')
            check(norm2(R-P)<=2*min(k,d-k),'actual_universal_movement_cap')
# Finite grid spacing, transfer and exception threshold exact rational controls.
for d in range(2,65):
    tau=Q(1,64);m=(1024*d**3).bit_length();h=tau/2**m
    check(h<=tau/(1024*d**3),'finite_grid_spacing')
    for gamma in [4*h,8*h,Q(1,100),Q(1,3),Q(1)]:
        if gamma<4*h:continue
        # Worst multiplicative eigenvalue changes satisfy new head >=(1-h)*head and new tail<=tail.
        check(1-(1-gamma)/(1-h)>=gamma/2,'finite_grid_relative_gap_transfer')
print(json.dumps(dict(sorted(ct.items())),sort_keys=True,indent=2))
