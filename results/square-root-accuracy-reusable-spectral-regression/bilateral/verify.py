#!/usr/bin/env python3
from collections import Counter
from itertools import product
import json, sympy as s
I=s.I; Q=s.Rational; M=s.Matrix
counts=Counter()
def H(A): return A.conjugate().T
def clean(A): return A.applyfunc(s.expand)
def eq(A,B): return A.shape==B.shape and all(s.expand(x)==0 for x in A-B)
def check(b,name): assert bool(b),name; counts[name]+=1
def psd(A):
    A=clean(A); assert eq(A,H(A))
    for i in range(A.rows):
        p=A[0,0]
        if p<0:return False
        if p==0:
            if any(A[0,j]!=0 for j in range(1,A.cols)):return False
            A=A[1:,1:]
        else: A=clean(A[1:,1:]-A[1:,0]*A[0,1:]/p)
    return True
def cap(A,b): return psd(b*b*s.eye(A.cols)-H(A)*A)
def rot(n,i,j,t,phase=1):
    a=(1-t*t)/(1+t*t); b=2*t/(1+t*t); O=s.eye(n)
    O[i,i]=O[j,j]=a; O[i,j]=b*phase; O[j,i]=-b*s.conjugate(phase)
    return O
def cols(A):
    X=A.columnspace();return M.hstack(*X) if X else s.zeros(A.rows,0)
def proj(A):
    U=cols(A);return clean(U*(H(U)*U).inv()*H(U)) if U.cols else s.zeros(A.rows)
def hmat(B): return s.zeros(B.rows).row_join(B).col_join(H(B).row_join(s.zeros(B.cols)))
def orthcols(n,d):return s.eye(n)[:,:d]
def select(N,idx):return M.hstack(*(s.eye(N)[:,i] for i in idx)) if idx else s.zeros(N,0)
def diagrect(n,d,ls):
    A=s.zeros(n,d)
    for j,x in enumerate(ls):A[j,j]=x
    return A
def restrict(K,idx):return K.extract(idx,idx)
def schur_transfer(B,L,R,E,n,d,g,perturb=True,physical=True,Lphys=None,Rphys=None,Qleft=None,Qright=None):
    # All inputs in coordinates relative to the actual orthogonal allowable banks.
    # Work in these coordinates, then test original physical coefficient factors.
    Ntot=n+d; K=s.eye(Ntot)-hmat(B); l=len(L);r=len(R)
    O=[j for j in range(Ntot) if j not in L]; V=[j for j in range(Ntot) if j not in R]
    T=[j for j in V if j not in L]; S=L+R
    EL=select(Ntot,L); ER=select(Ntot,R); EO=select(Ntot,O); EV=select(Ntot,V); ET=select(Ntot,T)
    Ep=s.zeros(n,E.cols).col_join(E)
    KO=clean(H(EO)*K*EO); KV=clean(H(EV)*K*EV); KT=clean(H(ET)*K*ET)
    check(psd(KO-g*s.eye(len(O))) and psd(2*s.eye(len(O))-KO),"actual left-forbidden restriction positive")
    check(psd(KV-g*s.eye(len(V))) and psd(2*s.eye(len(V))-KV),"actual right-forbidden restriction positive")
    check(psd(KT-g*s.eye(len(T))),"actual T restriction positive")
    J=s.eye(Ntot)-Ep*H(Ep)
    check(eq(H(Ep)*Ep,s.eye(E.cols)),"actual ordinary right bank orthogonal")
    check(psd(clean(J*K*J)),"actual dilation positive on ordinary-bank complement")
    KST=K.extract(S,T)
    GS=clean(K.extract(S,S)-KST*KT.inv()*H(KST))
    GL=GS[:l,:l]; Z=GS[:l,l:]; GR=GS[l:,l:]
    check(psd(GL-g*s.eye(l)) and psd(s.eye(l)-GL),"actual G_L condition")
    check(psd(GR-g*s.eye(r)) and psd(s.eye(r)-GR),"actual G_R condition")
    W=clean(EL-EO*KO.inv()*H(EO)*K*EL)
    F=clean(-H(EL)*K*EO*KO.inv()*H(EO)*Ep)
    check(eq(H(Ep)*W,H(F)),"actual E overlap of harmonic extension")
    check(eq(H(W)*K*W,GL-Z*GR.inv()*H(Z)),"actual harmonic energy equals double Schur")
    check(eq(H(EO)*K*W,s.zeros(len(O),l)),"actual harmonic zero relation")
    def decode(q):
        if not q.cols:return s.zeros(l,r),s.zeros(Ntot,0)
        X=clean(GL.inv()*q); U=clean(EV*KV.inv()*H(EV)*EL*q)
        MM=clean(H(q)*X); NN=clean(H(Z)*X)
        check(eq(H(EL)*U,X),"actual direct solve left readout")
        check(eq(H(q)*H(EL)*U,MM),"actual direct solve Gram readout")
        check(eq(H(ER)*K*U,NN),"actual direct solve right readout")
        Y=clean(-q*MM.inv()*H(NN)); return Y,U
    q=cols(F); Y,U=decode(q)
    Yfull=EL*Y*H(ER); Ynd=Yfull[:n,n:]
    check(Y.rank()<=E.cols,"actual transfer rank")
    check(cap(B-Ynd,1),"actual full bilateral spectral residual")
    check(psd(clean(GS+hmat(Y))),"actual corrected Schur positive")
    check(psd(clean(K+hmat(Ynd))),"actual corrected full dilation positive")
    if physical:
        Bb=clean(Qleft*B*H(Qright)); YY=clean(Qleft*Ynd*H(Qright))
        check(cap(Bb-YY,1),"actual oblique physical residual")
        # redundant original coefficient columns/rows, actual physical rank output
        left0=Lphys[:,:l]; right0=Rphys[:r,:]
        left=left0.row_join(left0[:,0]+2*left0[:,-1]); right=right0.col_join(right0[0,:]-right0[-1,:])
        qleft=clean(Qleft*select(n,L)*q)
        if q.cols:
            XX=clean(left0.pinv()*qleft)
            NN=clean(H(ER)*K*U)
            bank=clean(Qright*select(d,[i-n for i in R])*NN)
            RR=clean(H(right0).pinv()*bank)
            MM=clean(H(q)*GL.inv()*q)
            leftfactor=XX.col_join(s.zeros(1,XX.cols)); rightfactor=RR.col_join(s.zeros(1,RR.cols))
            Xcoef=clean(-leftfactor*MM.inv()*H(rightfactor))
            check(eq(left*Xcoef*right,YY),"actual redundant bilateral coefficient factors")
            check(Xcoef.rank()<=E.cols,"actual coefficient rank")
        # Arbitrary approximate physical range Fhat, q need not be orthonormal:
        # exact expression (2) is invariant under invertible basis change.
    if perturb and q.cols:
        for nu in (Q(1,10000000),Q(1,20000000)):
            Fhat=clean(F+nu*orthcols(l,F.cols)); qp=cols(Fhat)
            Yp,_=decode(qp); Pq=proj(qp); h=2*nu; K0=4; theta=20*K0*K0*h/g**2
            check(cap((s.eye(l)-Pq)*F,h),"actual approximate-bank missed norm")
            check(psd(clean((1+theta)**2*GL-(Z+Yp)*GR.inv()*H(Z+Yp))),"actual robust weighted residual bound")
            Ypn=(EL*Yp*H(ER))[:n,n:]
            check(psd(clean(K+hmat(Ypn)+theta*s.eye(Ntot))),"actual ambient negative floor")
            check(cap(B-Ypn,1+theta),"actual robust full regression")
    return F,Ynd

# Actual oblique, nonsquare, real and complex rational instances with a
# non-eigenvector E and nontrivial forbidden couplings on both sides.
for phase,k,n,d in product((1,I),(1,2),(4,),(4,5)):
    l=r=3; L=list(range(l)); R=list(range(n,n+r));g=Q(1,4)
    # diagonal high singular part; dense small signed perturbation in both forbidden blocks.
    B=diagrect(n,d,[2,Q(3,2) if k==2 else Q(3,5),Q(1,3),Q(1,5)])
    B[0,-1]=phase*Q(1,17); B[-1,0]=Q(1,19); B[-1,1]=-phase*Q(1,23)
    B[1,-1]=Q(1,29); B[2,0]=phase*Q(1,31); B[0,2]=Q(1,37); B=clean(B)
    E=rot(d,0,d-1,Q(1,13),phase)[:,:k]
    QL=rot(n,0,n-1,Q(1,7),phase)*rot(n,1,n-1,Q(1,11),1)
    QR=rot(d,0,d-1,Q(1,5),phase)*rot(d,1,d-1,Q(1,9),1)
    LP=clean(QL[:,:l]*s.diag(1,2,3)); RP=clean(s.diag(2,1,3)*H(QR[:,:r]))
    F,Y=schur_transfer(B,L,R,E,n,d,g,True,True,LP,RP,QL,QR)
    check(F.rank()>0,"actual nonzero harmonic transfer")

# Exact rank-deficient F even with two admissible E columns; empty/one-sided
# variables as limiting geometry (T may be empty).
for phase in (1,I):
    n=d=3; B=s.diag(2,Q(1,4),Q(1,3)); E=s.eye(d)[:,:2]
    F,Y=schur_transfer(B,[0,2],[3,5],E,n,d,Q(1,2),False,False)
    check(F.rank()==1 and Y.rank()==1,"actual rank-deficient transfer")
    for L,R in (([0,1,2],[3,4,5]),([0,2],[3,4,5]),([0,1,2],[3,5])):
        F,Y=schur_transfer(B,L,R,E,n,d,Q(1,2),False,False)
        check(cap(B-Y,1),"actual empty eliminated support")

# Search exact failures of naive projected top truncation in the ORIGINAL
# two-sided problem. Transform to allowable coordinate axes, E non-weighted.
fail=0
for t,u in product((Q(1,7),Q(1,5),Q(1,4)),repeat=2):
    n=d=3; QL=rot(n,0,2,t); QR=rot(d,0,2,u)
    # B's true top right bank in the oblique physical realization.
    B=clean(H(QL)*s.diag(2,Q(3,4),Q(1,3))*QR); E=H(QR)*s.eye(d)[:,:1]
    P=s.diag(1,1,0); g=Q(1,100)
    if not cap((s.eye(n)-P)*B,1-g) or not cap(B*(s.eye(d)-P),1-g):continue
    F,Y=schur_transfer(B,[0,1],[3,4],E,n,d,g,False,False)
    Qn=proj(P*B*E); naive=Qn*B*P
    if not cap(B-naive,1):fail+=1;check(True,"literal naive doubly-projected truncation failure")
check(fail>0,"nonvacuous naive failure")

# Literal two fixed padded solves, polynomial projector surrogates, and
# physical recovered coefficients, at the actual proof tolerances, in small
# nontrivial coordinate banks. Rank-one basis scale cancels from (2).
for phase in (1,I):
    n=d=2; N=4; g=Q(1,5); K0=3; ss=g**3/(1000*K0**2); rho=g*g*ss/(100*K0**2)
    B=M([[Q(3,2),phase*Q(1,8)],[Q(1,9),Q(1,4)]]); K=s.eye(N)-hmat(B); HB=hmat(B)
    E=rot(2,0,1,Q(1,10),phase)[:,:1]; Ep=s.zeros(2,1).col_join(E)
    PL=s.diag(1,0,0,0); PR=s.diag(0,0,1,0)
    A=select(N,[0]); C=select(N,[2]);
    j=1
    while Q(7,8)**j>rho:j+=1
    # orthonormal surrogate Gram=I, finite geometric polynomial exactly
    scale=1-Q(3,4)**j; PLp=scale*PL; PRp=scale*PR
    check(cap(PL-PLp,rho) and cap(PR-PRp,rho),"literal finite polynomial projector tolerance")
    def padded(P,Pp,rhs):
        R0=s.eye(N)-P; Rp=s.eye(N)-Pp
        M0=clean(s.eye(N)-R0*HB*R0); Mp=clean(s.eye(N)-Rp*HB*Rp)
        check(psd(M0-g*s.eye(N)) and psd(2*s.eye(N)-M0),"actual padded exact SPD guards")
        check(psd(Mp-g*s.eye(N)/2) and psd(3*s.eye(N)-Mp),"actual padded approximate SPD guards")
        check(cap(Mp-M0,2*K0*rho),"actual padded matrix perturbation")
        check(cap(Mp.inv()-M0.inv(),4*K0*rho/g**2),"actual padded inverse difference")
        sol=clean(Mp.inv()*rhs+ss/(100*K0)*s.eye(N)[:,1]); true=clean(M0.inv()*rhs)
        check(cap(sol-true,ss/(10*K0)),"actual fixed solve approximate action")
        return sol,true
    U,F0=padded(PL,PLp,Ep)
    Fp=clean(-PLp*K*U); F=clean(-PL*K*F0)
    check(cap(Fp-F,ss/2),"actual first transferred bank error")
    check(Fp.rank()==1,"actual nonzero physical approximate left bank")
    Qf=A # exact orthonormal normalization of this nonzero rank-one physical span
    check(eq((s.eye(N)-Qf*H(Qf))*Fp,s.zeros(N,1)),"literal approximate bank physical basis")
    U2,Utrue=padded(PR,PRp,Qf)
    Mt=clean(H(Qf)*Utrue); Nt=clean(PR*K*Utrue)
    Mh=clean((H(Qf)*U2+H(U2)*Qf)/2); Nh=clean(PRp*K*U2)
    check(cap(Mh-Mt,ss/(10*K0)),"actual final Gram error")
    check(cap(Nh-Nt,ss/2),"actual final right-bank error")
    check(psd(Mh-s.eye(1)/2),"actual final Gram coercivity")
    Y=clean(-Qf*Mt.inv()*H(Nt)); Yp=clean(-Qf*Mh.inv()*H(Nh))
    check(cap(Yp-Y,2*ss/g),"actual final correction perturbation")
    # This is the actual rank-one coefficient, with true physical A and C.
    Xcoef=clean(-Mh.inv()*H(C)*Nh) # scalar conjugate below by using Nh* C
    Xcoef=clean(-Mh.inv()*H(Nh)*C)
    check(eq(Qf*Xcoef*H(C),Yp),"actual physical surrogate coefficient reconstruction")
    check(cap(B-Yp[:n,n:],1+g),"actual final normalized residual bound")

# Independent literal Chebyshev inverse polynomial at rational spectrum
# and non-coordinate RHS. Exact residual recurrence, no floating tests.
for g in (Q(1,10),Q(1,5),Q(1,2)):
    a=g/2; b=Q(3); center=(a+b)/2; radius=(b-a)/2
    V=rot(3,0,2,Q(1,3),I); K=clean(V*s.diag(a,1,b)*H(V)); X=clean((center*s.eye(3)-K)/radius)
    c=center/radius; B=M([1,I,2]); t0=1;t1=c;T0=s.eye(3);T1=X
    for order in range(1,15):
        if order>1:t0,t1=t1,2*c*t1-t0;T0,T1=T1,clean(2*X*T1-T0)
        res=clean(T1*B/t1); sol=clean(K.inv()*(B-res))
        check(eq(K*sol,B-res),"actual Chebyshev residual inverse identity")
        check(cap(T1/t1,1/t1),"actual Chebyshev interval residual cap")
        check(cap(sol-K.inv()*B,4/(a*t1)),"actual Chebyshev physical inverse error")

# Exact OPT=0 with redundant A,C and literal rank coefficient; distinct
# forbidden witness when one physical span misses input.
for phase in (1,I):
    A=M([[1,0,1],[0,1,0],[1,1,1]]); C=M([[1,0,1],[0,1,2],[1,0,1]])
    U=M([[1],[phase],[2]]); V=M([[1],[2],[phase]]); B=clean(A*U*H(V)*C)
    Y=cols(B); Z=clean(Y.pinv()*B); U0=clean(A[:,:2].pinv()*Y); V0=clean(H(C[:2,:]).pinv()*H(Z))
    U1=U0.col_join(s.zeros(1,U0.cols)); V1=V0.col_join(s.zeros(1,V0.cols))
    check(eq(A*U1*H(V1)*C,B),"literal rank-deficient exact zero branch physical factor")
    check((U1*H(V1)).rank()<=1,"literal exact zero branch rank")
print(json.dumps({"result":"PASS","total":sum(counts.values()),"checks":dict(sorted(counts.items()))},sort_keys=True,indent=2))
