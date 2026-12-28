#!/usr/bin/env python3
import json, sympy as s
from collections import Counter
from fractions import Fraction as Fr
from itertools import product
Q=s.Rational; I=s.I; M=s.Matrix
counts=Counter()
def H(A):return A.conjugate().T
def clean(A):return A.applyfunc(s.expand)
def eq(A,B):return A.shape==B.shape and all(s.expand(x)==0 for x in A-B)
def check(b,name):assert bool(b),name;counts[name]+=1
def inertia(A):
    A=clean(A); assert eq(A,H(A)); pos=neg=zer=0
    while A.rows:
        n=A.rows; i=next((i for i in range(n) if A[i,i]!=0),None)
        if i is not None:
            idx=[i]+[j for j in range(n) if j!=i]; A=A.extract(idx,idx); p=A[0,0]
            pos+=int(bool(p>0));neg+=int(bool(p<0))
            A=clean(A[1:,1:]-A[1:,0]*A[0,1:]/p)
        else:
            ij=next(((i,j) for i in range(n) for j in range(i+1,n) if A[i,j]!=0),None)
            if ij is None:zer+=n;break
            i,j=ij; idx=[i,j]+[l for l in range(n) if l not in (i,j)]; A=A.extract(idx,idx)
            pos+=1;neg+=1;A=clean(A[2:,2:]-A[2:,:2]*A[:2,:2].inv()*A[:2,2:])
    return pos,neg,zer
def psd(A):return inertia(A)[1]==0
def cap(A,b):return psd(b*b*s.eye(A.cols)-H(A)*A)
def rot(n,i,j,t,phase=1):
    a=(1-t*t)/(1+t*t); b=2*t/(1+t*t);V=s.eye(n)
    V[i,i]=V[j,j]=a;V[i,j]=b*phase;V[j,i]=-b*s.conjugate(phase);return V
def cols(A):
    cc=A.columnspace();return M.hstack(*cc) if cc else s.zeros(A.rows,0)
def proj(A):
    X=cols(A);return clean(X*(H(X)*X).inv()*H(X)) if X.cols else s.zeros(A.rows)
def hblock(C,D,F):return C.row_join(D).col_join(H(D).row_join(F))
def clamp(ts,p,q):
    a=[Q(0)]*len(ts)
    for i in sorted((i for i,t in enumerate(ts) if t>0),key=lambda i:ts[i],reverse=True)[:p]:a[i]=ts[i]
    for i in sorted((i for i,t in enumerate(ts) if t< -1),key=lambda i:ts[i])[:q]:a[i]=ts[i]+1
    return a
# Exact rational Chebyshev inverse polynomial from specified g,tau.
def fr(x):return Fr(int(s.numer(x)),int(s.denom(x)))
def sq(x):return Q(x.numerator,x.denominator)
def cheb(g):
    g=fr(g); tau=g*g/1000;c=(2+g)/(2-g);q=[c,-2/(2-g)]
    v0=[Fr(1)];v1=q[:];t0=Fr(1);t1=c;N=1
    while t1<1/(g*tau):
        vv=[Fr(0)]*(len(v1)+1)
        for j,a in enumerate(v1):vv[j]+=2*c*a;vv[j+1]+=2*q[1]*a
        for j,a in enumerate(v0):vv[j]-=a
        v0,v1=v1,vv;t0,t1=t1,2*c*t1-t0;N+=1
    assert v1[0]==t1
    pp=[-a/t1 for a in v1[1:]]
    return pp,N,t1
def affine(pp,a):
    # p(1+a z) coefficients by exact polynomial Horner.
    a=fr(a);v=[pp[-1]]
    for c in reversed(pp[:-1]):
        w=v+[Fr(0)]
        for j,x in enumerate(v): w[j+1]+=a*x
        w[0]+=c;v=w
    return v
def horner(pp,x):
    z=Fr(0)
    for c in reversed(pp):z=z*fr(x)+c
    return sq(z)
def combine(hs,pp,a):
    coeff=affine(pp,a); X=s.zeros(hs[0].rows)
    for c,Hj in zip(coeff,hs):X+=sq(c)*Hj
    return clean(X)
def moments(F,D,order):
    X=H(D); G=[]
    for j in range(order):
        G.append(clean(D*X));X=clean(F*X)
    return G
def dil(B):return s.zeros(B.rows).row_join(B).col_join(H(B).row_join(s.zeros(B.cols)))
def select(n,idx):return M.hstack(*(s.eye(n)[:,i] for i in idx)) if idx else s.zeros(n,0)
# Actual rectangular signed/complex coordinate blocks and noncommuting
# dilation moment recurrence. Rotate both physical spaces independently.
for phase,d in product((1,I),(4,5)):
    n=4;r=2;g=Q(1,10);tau=g*g/1000;pp,N,den=cheb(g);b0=Q(3,4)
    B=s.zeros(n,d);B[0,0]=Q(3);B[1,1]=-2;B[2,0]=phase*Q(1,3);B[3,1]=Q(1,4)
    B[0,2]=Q(1,5);B[1,3]=phase*Q(1,6);B[2,2]=Q(1,4);B[3,3]=-Q(1,5)
    if d==5:B[2,4]=phase*Q(1,7)
    P=s.diag(1,1,0,0);Qp=s.diag(1,1,*([0]*(d-2)))
    check(cap((s.eye(n)-P)*B,b0) and cap(B*(s.eye(d)-Qp),b0),"actual two physical forbidden bounds")
    Hh=dil(B);S=select(n+d,[0,1,n,n+1]);R=select(n+d,[i for i in range(n+d) if i not in (0,1,n,n+1)])
    HH=clean(H(S)*Hh*S);F0=clean(H(R)*Hh*R/b0);D0=clean(H(S)*Hh*R/b0)
    check(cap(F0,1) and cap(D0,1),"actual dilation complement and cross caps")
    hs=moments(F0,D0,len(pp))
    for j in range(8):
        check(eq(hs[j],D0*F0**j*H(D0)),"actual literal full dilation moment recurrence")
    UL=rot(n,0,n-1,Q(1,7),phase)*rot(n,1,n-1,Q(1,9))
    UR=rot(d,0,d-1,Q(1,5),phase)*rot(d,1,d-1,Q(1,11))
    BB=clean(UL*B*H(UR));A=UL[:,:3].row_join(UL[:,0]+UL[:,1]);C=H(UR[:,:3]);C=C.col_join(C[0,:]+2*C[1,:]);LA=s.eye(r).col_join(s.zeros(2,r));LC=LA
    for beta in (Q(6,5),Q(9,5),Q(5,2),Q(4)):
        a=b0/beta;check(beta>=(1+4*g)*b0,"actual scale guard")
        K=s.eye(n+d)-Hh/beta;KT=clean(H(R)*K*R)
        G=clean(H(S)*K*S-H(S)*K*R*KT.inv()*H(R)*K*S)
        Gh=clean(s.eye(2*r)-HH/beta-a*a*combine(hs,pp,-a))
        check(cap(Gh-G,tau),"actual full small moment Schur error")
        check(psd(KT-g*s.eye(KT.rows)),"actual positive T restriction")
        check(inertia(G)[1]==inertia(K)[1],"actual Schur negative inertia matches full dilation")
        gl=G[:r,:r];gr=G[r:,r:]
        check(psd(gl-g*s.eye(r)) and psd(gr-g*s.eye(r)),"actual exact block coercivity")
        glh=Gh[:r,:r];grh=Gh[r:,r:];Z=Gh[:r,r:]
        check(psd(glh-g*s.eye(r)/2) and psd(grh-g*s.eye(r)/2),"actual approximate block coercivity")
        check(eq(glh,s.diag(*glh.diagonal())) and eq(grh,s.diag(*grh.diagonal())) and eq(Z,s.diag(*Z.diagonal())),"actual coordinate weighted small core")
        score=[s.expand(Z[i,i]*s.conjugate(Z[i,i])/(glh[i,i]*grh[i,i])) for i in range(r)]
        for k in (0,1,2):
            keep=sorted(range(r),key=lambda j:score[j],reverse=True)[:k]
            # Exact P_k Mhat truncation; scalar inverse-root factors cancel,
            # so actual correction is rational even when Choleskys irrational.
            Y=s.diag(*[-Z[j,j] if j in keep else 0 for j in range(r)])
            small=clean(Gh+dil(Y));accept=psd(small+g*s.eye(2*r)/4)
            if inertia(K)[1]<=k:check(accept,"actual true feasible rank forces small acceptance")
            if not accept:
                check(inertia(K)[1]>k,"actual rank rejection in nonvacuous trial");continue
            check(Y.rank()<=k,"actual small rank-capped correction")
            Yphys=S*dil(Y)*H(S);YY=Yphys[:n,n:]
            check(cap(B-beta*YY,(1+g)*beta),"actual full accepted physical residual")
            X=clean(beta*LA*Y*H(LC))
            check(eq(A*X*C,beta*UL*YY*H(UR)),"actual nested redundant bilateral coefficient factors")
            check(X.rank()<=k,"actual coefficient rank")
            check(cap(BB-A*X*C,(1+g)*beta),"actual rotated bilateral accepted residual")
# Zero complement, same stored small core serves exact rank and lower rank.
for phase in (1,I):
    B=s.diag(3,phase*2,0);A=s.eye(3)[:,:2];C=H(s.eye(3)[:,:2]);Y=s.diag(3,phase*2)
    check(eq(A*Y*C,B),"actual zero rank-budget exact branch")
    check(Y.rank()==2,"actual stored core exact rank test")
    Y1=s.diag(3,0);check(cap(B-A*Y1*C,2),"same zero-forbidden bank lower-rank solution")
print(json.dumps({"result":"PASS","total":sum(counts.values()),"checks":dict(sorted(counts.items()))},sort_keys=True,indent=2))
