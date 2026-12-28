#!/usr/bin/env python3
from collections import Counter
import itertools,json
import sympy as s
I=s.I; Q=s.Rational; M=s.Matrix; counts=Counter()
def adj(A):return A.conjugate().T
def simp(A):return A.applyfunc(s.expand)
def zero(A):return all(s.expand(x)==0 for x in A)
def ck(v,k):assert bool(v),k;counts[k]+=1
def psd(A):
    A=simp(A); assert zero(A-adj(A)); n=A.rows
    while n:
        p=A[0,0]
        if p<0:return False
        if p==0:
            if any(A[0,j]!=0 for j in range(1,n)):return False
            A=A[1:,1:]
        else:A=simp(A[1:,1:]-A[1:,0]*A[0,1:]/p)
        n-=1
    return True
def cap(A,r):return psd(r*r*s.eye(A.cols)-adj(A)*A)
def rot(n,i,j,t,phase):
    a=(1-t*t)/(1+t*t); b=2*t/(1+t*t); R=s.eye(n)
    R[i,i]=R[j,j]=a;R[i,j]=b*phase;R[j,i]=-b*s.conjugate(phase)
    return R
def proj(A):
    cols=A.columnspace()
    if not cols:return s.zeros(A.rows)
    U=M.hstack(*cols)
    return simp(U*(adj(U)*U).inv()*adj(U))
def f2(A):return s.expand(s.trace(adj(A)*A))
# Full physical cases, including rotated arbitrary admissible E, mixed complex
# Hermitian metrics, and exact coefficient factors in a redundant A.
for phase,t,u,k in itertools.product((1,I),(Q(1,3),Q(1,7)),(Q(1,5),Q(1,10)),(1,2)):
    n=4; A0=rot(n,0,3,t,phase)[:,:3]
    A=A0.row_join(A0[:,0]+2*A0[:,1])
    P=proj(A)
    V=rot(n,0,2,u,phase)*rot(n,1,3,t,phase)
    B=s.diag(4,2,1,Q(1,2))*adj(V)
    C=simp(P*B); D=simp((s.eye(n)-P)*B)
    # Admissible E is deliberately not the literal top bank.
    E=V*rot(n,0,3,Q(1,29),phase)[:,:k]
    beta=Q(5,2) if k==1 else Q(3,1)
    Eperp=s.eye(n)-E*adj(E)
    ck(zero(adj(E)*E-s.eye(k)),"physical orthogonal right E")
    ck(cap(B*Eperp,beta),"literal admissible unweighted projector")
    W=simp(beta*beta*s.eye(n)-adj(D)*D)
    ck(psd(W-Q(1,4)*s.eye(n)),"actual SPD weight")
    ck(psd(simp(Eperp*(W-adj(C)*C)*Eperp)),"actual form on E complement")
    F=simp(C*W.inv()*E); P1=proj(F)
    ck(zero((s.eye(n)-P1)*F),"literal exact transfer inclusion")
    ck(psd(s.eye(n)-simp((s.eye(n)-P1)*C*W.inv()*adj(C)*(s.eye(n)-P1))),"actual weighted residual lemma")
    ck(cap(B-P1*B,beta),"actual regression spectral error")
    # Actual coefficient solution with redundant-column design
    L=A0.pinv()*F; Y=F.pinv()*B
    coeff=M.vstack(L,s.zeros(1,L.cols))*Y
    ck(zero(A*coeff-P1*B),"actual coefficient factor reconstruction")
    ck(coeff.rank()<=k,"literal rank output")
    # Perturb F in true col(A) by small rational amounts, then bound via h;
    # use a rational overestimate of h rather than numerical singular values.
    for nu in (Q(1,1000),Q(1,5000),Q(1,10000)):
        FF=simp(F+nu*A0[:,:k]); Qp=proj(FF); h=nu*2
        ck(cap((s.eye(n)-Qp)*F,h),"actual perturbed transfer missed norm")
        # ||C||<=5 and sqrt(||W||)<=beta; use explicit bound.
        bound=1+(beta+5)*h
        ck(psd(bound*bound*s.eye(n)-simp((s.eye(n)-Qp)*C*W.inv()*adj(C)*(s.eye(n)-Qp))),"actual robust weighted inequality")
        ck(cap(B-Qp*B,beta*bound),"actual perturbed regression residual")
# Deliberately rank-deficient transfer F, preference for exact low rank rather
# than forcing inversion of Gram(F).
for phase in (1,I):
    V=rot(4,0,2,Q(1,3),phase)
    B=s.diag(4,3,2,1)*adj(V);P=s.diag(1,0,1,1)
    C=P*B;D=(s.eye(4)-P)*B; E=V[:,:2]; beta=Q(7,2)
    W=simp(beta*beta*s.eye(4)-adj(D)*D)
    F=simp(C*W.inv()*E); Qp=proj(F)
    ck(F.rank()==1,"actual rank-deficient transfer")
    ck(cap(B-Qp*B,beta),"actual rank-deficient target")
# Search literal examples in which truncating onto the unweighted projected
# right singular vectors fails while transferred Q succeeds.
bad=0
for t,u,k in itertools.product((Q(1,3),Q(1,2),Q(1,7),Q(1,5)),(Q(1,4),Q(1,3),Q(1,2)),(1,2)):
    B=s.diag(5,3,2,1)
    A0=rot(4,0,3,t,1)*rot(4,1,3,u,1)
    A0=A0[:,:3];P=proj(A0);C=P*B;D=(s.eye(4)-P)*B
    E=s.eye(4)[:,:k]
    for beta in (Q(31,10),Q(33,10),Q(7,2),Q(4)):
        W=simp(beta*beta*s.eye(4)-adj(D)*D)
        if not psd(W-Q(1,1000)*s.eye(4)) or not cap(B*(s.eye(4)-E*adj(E)),beta):continue
        Fo=simp(C*W.inv()*E);Qoe=proj(C*E);Qt=proj(Fo)
        ck(cap(B-Qt*B,beta),"actual transfer across oblique cases")
        if not cap(B-Qoe*B,beta):
            bad+=1;ck(True,"actual naive projected-bank failure")
ck(bad>0,"nonvacuous naive failure")
# Literal symmetric finite polynomial projection surrogate and actual shifted
# inverse, including noncommuting metric and exact residual identity.
for phase in (1,I):
 for t in (Q(1,7),Q(1,13)):
    U0=rot(4,0,3,t,phase)[:,:3]; T=U0*s.diag(1,Q(3,4),Q(5,4)); G=adj(T)*T
    P=proj(T); B=s.diag(4,2,1,Q(1,2));E=s.eye(4)[:,:1]
    Mnorm=5; delta=Q(1,100); beta=Q(5,2); K=Q(2)
    for J in (48,64):
      series=s.zeros(3); V=s.eye(3)
      for j in range(J):series+=V/4;V=simp(V*(s.eye(3)-G/4))
      Pj=simp(T*series*adj(T));rho=Q(7,8)**J
      ck(psd(Pj) and psd(P-Pj) and cap(P-Pj,rho),"actual polynomial projection guard")
      ck(zero(P*Pj-Pj),"actual physical projection range")
      D=(s.eye(4)-P)*B;Dr=(s.eye(4)-Pj)*B
      ck(zero(adj(Dr)*Dr-adj(D)*D-adj(B)*(P-Pj)**2*B),"actual fixed surrogate identity")
      W=simp(s.eye(4)-adj(Dr)*Dr/beta**2)
      ck(psd(W-delta*s.eye(4)) and psd(s.eye(4)-W),"actual shifted SPD condition")
      C=P*B/beta
      ck(psd((s.eye(4)-E*adj(E))*(W-adj(C)*C)*(s.eye(4)-E*adj(E))),"actual safe shifted witness")
      Winv=W.inv(); X=Winv*E; tau=delta/(100*(K+1)**2)
      Up=X+tau*s.eye(4)[:,2]/2
      rho2=delta**2/(100*(K+1)**2)
      # Exact higher-accuracy surrogate from same T.
      S2=s.zeros(3);V2=s.eye(3)
      for j in range(128):S2+=V2/4;V2=simp(V2*(s.eye(3)-G/4))
      P2=simp(T*S2*adj(T))
      ck(cap(P-P2,rho2),"actual sharper assembly surrogate")
      Z0=simp(S2*adj(T)*(B/beta)*Up)
      Fp=simp(T*Z0);F=simp(C*X);h=delta/(20*(K+1))
      ck(cap(Fp-F,h),"actual perturbed shifted transfer bound")
      Qp=proj(Fp);Xcoef=Z0*Fp.pinv()*B
      ck(zero(T*Xcoef-Qp*B),"actual coefficient preservation after surrogate")
      ck(cap(B-T*Xcoef,beta*(1+delta/10)),"actual full residual ledger")
# exact zero branch physical factor and rank-deficient design
for phase in (1,I):
 A=s.Matrix([[1,0,1],[0,1,1],[1,1,2],[0,0,0]])
 U=M([[1,0],[0,phase],[1,-phase]])
 Z=M([[1,2,0],[0,1,2]])
 Y=A*U; B=Y*Z
 S=M([[1,0,0,1],[0,1,0,0],[0,0,1,0]])
 A0=A[:,:2]
 Ys=Y.columnspace(); Yb=M.hstack(*Ys)
 Zb=Yb.pinv()*B;U0=(S*A0).pinv()*S*Yb
 ck(zero(A0*U0-Yb) and zero(A0*U0*Zb-B),"actual exact zero regression")
 ck((U0*Zb).rank()<=2,"actual rank zero-optimal factor")
print(json.dumps({"result":"PASS","total":sum(counts.values()),"checks":dict(sorted(counts.items()))},sort_keys=True,indent=2))
