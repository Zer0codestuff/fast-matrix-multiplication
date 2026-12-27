#!/usr/bin/env python3
import itertools as it,json,random,math
import sympy as sp
from collections import Counter
Q=sp.Rational; rng=random.Random(1852); ct=Counter()
def check(test,label): assert bool(test),label;ct[label]+=1
def hstack(xs,d):return sp.Matrix.hstack(*xs) if xs else sp.zeros(d,0)
def basis(X):return hstack(X.columnspace(),X.rows)
def proj(X):
    X=basis(X)
    return X*(X.T*X).inv()*X.T if X.cols else sp.zeros(X.rows)
def norm2(X):return sp.trace(X.T*X)
def intersection_dim(A,B):return A.rank()+B.rank()-A.row_join(B).rank()
def rank_padding(H,k,old=[]):
    d=H.rows;W=basis(H);chosen=[];I=sp.eye(d)
    for i in list(old)+[i for i in range(d) if i not in old]:
        if W.cols==k:break
        v=I[:,i];P=W.row_join(v)
        if P.rank()>W.cols:W=P;chosen.append(i)
    assert W.cols==k
    return W,chosen
def count_above(A,x):
    z=sp.Symbol('z'); c=sp.Poly(A.charpoly(z).as_expr().subs(z,z+x),z).all_coeffs();s=[sp.sign(a) for a in c if a!=0]
    return sum(a!=b for a,b in zip(s,s[1:]))
def random_int(d,r):return sp.Matrix(d,r,[rng.randrange(-3,4) for _ in range(d*r)])
# Actual coordinate padding with both ranks changing in arbitrary signs. Two states share a common span bank.
for d in range(3,8):
    for k in range(2,d):
        for trial in range(9):
            h0=rng.randrange(k);h1=rng.randrange(k);hcommon=rng.randrange(min(h0,h1)+1)
            common=random_int(d,hcommon);V0=common.row_join(random_int(d,h0-hcommon));V1=common.row_join(random_int(d,h1-hcommon));B0=V0*V0.T;B1=V1*V1.T
            H0=basis(B0);H1=basis(B1);h0=H0.cols;h1=H1.cols;R=(B1-B0).rank()
            X,J=rank_padding(H0,k);Y,J1=rank_padding(H1,k,J);P0=proj(X);P1=proj(Y)
            inter=intersection_dim(H0,H1);E=sp.eye(d)[:,J]
            check(inter>=h0-R and inter>=h1-R,'actual_covariance_range_intersection')
            check(intersection_dim(E,H1)<=R,'actual_old_padding_intersection_bound')
            check(len(set(J)&set(J1))>=min(k-h1,k-h0-R),'actual_retained_coordinate_bound')
            check(intersection_dim(X,Y)>=max(0,k-3*R),'actual_common_rank_k_space')
            check(norm2(P0-P1)<=6*R,'actual_rank_deficient_recourse')
            check(P1*B1==B1 and sp.trace(P1)==k,'actual_padding_exact_zero_tail')
# Actual integer spectra certificate and low-order principal-bank Schur/resolvent formulas.
for d in range(3,7):
    for trial in range(8):
        r=rng.randrange(2,d+1);V=random_int(d,r);B=V*V.T;r=B.rank()
        if r<2:continue
        H=1
        while H<2+sp.trace(B):H*=2
        char=B.charpoly().all_coeffs();prod=(-1)**r*char[r]
        check(prod>=1 and prod.q==1,'actual_positive_eigenproduct_integer')
        I=[]
        for j in range(d):
            K=I+[j]
            if B.extract(K,K).det()>0:I.append(j)
        check(len(I)==r,'actual_principal_rank_bank')
        X=B[:,I];G=B.extract(I,I)
        check(X*G.inv()*X.T==B,'actual_cross_covariance')
        for k in range(1,r):
            p=r-k;L=Q(1,H**((k+p-1)//p)) if p<k else Q(1,H)
            check(count_above(B,L/2)>=k+1,'actual_integer_tail_and_cutoff_scale')
            delta=Q(1,2**12);nu=Q(1,10**8)*delta*L/(trial+2)**2
            check(nu<=delta*L/10**7,'actual_absolute_deficit_scale')
        # True positive inertia from literal saddle, complex rational resolvent.
        for t in (Q(1,4),Q(1),Q(4)):
            middle=-G+X.T*X/t
            check(count_above(B,t)==count_above(middle,Q(0)),'actual_low_saddle_inertia')
        for z in (Q(1,3)+sp.I*Q(1,2),-Q(1,4)+sp.I*Q(3,5)):
            middle=G+X.T*X/z
            # Compare resolvent action on a physical coordinate, instead of full symbolic inverse.
            v=sp.eye(d)[:,trial%d];u=v/z-X*middle.inv()*X.T*v/z**2
            check(all(sp.simplify(a)==0 for a in (B+z*sp.eye(d))*u-v),'actual_complex_resolvent_action')
# Exact low complement pullback; integer physical short X and rational W/F. Verify range, projector equality.
for d in range(3,8):
    for trial in range(8):
        r=rng.randrange(2,d+1);X=basis(random_int(d,r));r=X.cols
        if r<2:continue
        p=rng.randrange(1,r);W=random_int(d,p);S=proj(X)
        if (S*W).rank()!=p:continue
        F=sp.diag(*[Q(64+rng.randrange(5),64) for _ in range(d)]);T=F.inv();Xp=T*X;Wp=F*W;Sp=proj(Xp)
        N=hstack((W.T*X).nullspace(),r);U=X*N;P=S-proj(S*W);Pp=Sp-proj(Sp*Wp)
        check(P==proj(U),'actual_low_complement_rank_projector')
        check(Xp.T*Wp==X.T*W and (Sp*Wp).rank()==p,'actual_pullback_complement_gram')
        check(Pp==proj(T*U),'actual_pullback_complement_exact')
        check(sp.trace(Pp)==r-p and Pp*Pp==Pp,'actual_pullback_rank_and_idempotence')
# True gap-to-deficit inequality against rotated approximate eigenspaces, rational actual spectra.
for d in range(2,8):
    for k in range(1,d):
        B=sp.diag(*list(range(d,0,-1)));P=sp.diag(*([1]*k+[0]*(d-k)));I=sp.eye(d)
        for a,b in ((Q(3,5),Q(4,5)),(Q(99,101),Q(20,101)),(Q(1),Q(0))):
            U=sp.eye(d);U[k-1,k-1]=U[k,k]=a;U[k-1,k]=-b;U[k,k-1]=b;R=U*P*U.T
            defect=sp.trace(B*(P-R));gap=B[k-1,k-1]-B[k,k]
            check(gap*norm2(P-R)/2<=defect,'actual_ky_fan_gap_deficit')
# Rational grid approximation to ideal dyadic t, with exact integer square root of rational scaled values.
for d in range(2,65):
    tau=Q(1,64);eta=Q(1,100);T=23;g=tau*eta/(2**16*d*d*(T+1));h=tau/2**((int(tau/g)*128).bit_length());den=2**((int(1/g)*512).bit_length())
    check(h<=g/64 and Q(1,den)<=g/256,'actual_high_confidence_grid_spacing')
    for j in (0,1,3,7):
        t=1+j*tau/8+h/2;tg=1+int((t-1)/h)*h
        f=Q(math.isqrt(int(tg*den*den)),den)
        check(1<=f*f<=tg<=t and t-f*f<=g/16,'actual_rational_square_root_rounding')
    for ratio in [2*g,4*g,Q(1,2)]:check(1-(1-ratio)/(1-g/16)>=g,'actual_high_confidence_gap_transfer')
print(json.dumps(dict(sorted(ct.items())),indent=2,sort_keys=True))
