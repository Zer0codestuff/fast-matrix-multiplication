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
# One ordinary bank transfer, Hermitian but with arbitrary physical A and
# E deliberately not the exact top eigenbasis. The output Q may be nonrational
# orthonormal but its actual projector is rational and tested literally.
for phase,k,t in product((1,I),(1,2),(Q(1,9),Q(1,13))):
    V=rot(4,0,3,t,phase)*rot(4,1,2,Q(1,7),phase)
    B=clean(V*s.diag(4,-2,Q(1,2),Q(1,3))*H(V))
    A=rot(4,0,3,Q(1,21),phase)*rot(4,1,3,Q(1,17),1); A=A[:,:3]
    P=proj(A);B0=clean(P*B);D0=clean((s.eye(4)-P)*B)
    E=clean(V*rot(4,0,3,Q(1,31),phase)[:,:k]); beta=Q(5,2) if k==1 else Q(3,2)
    W=clean(beta**2*s.eye(4)-H(D0)*D0)
    check(psd(W-Q(1,100)*s.eye(4)),"actual one-sided common weight positive")
    J=s.eye(4)-E*H(E);check(psd(clean(J*(W-H(B0)*B0)*J)),"actual ordinary-bank complement condition")
    T=clean(B0*W.inv()*E);Qp=proj(T)
    check(cap((s.eye(4)-Qp)*B,beta),"actual Hermitian common bank residual")
    check(eq(P*Qp,Qp),"actual common bank allowable range")
    check(Qp.rank()<=k,"actual common bank rank")
# Full exact interval/inertia, actual robust signed clip with noncommuting
# L,U and perturbed approximate small eigenbasis. Rational Cholesky G is
# constructed by choosing D_j=sqrt(1−F_j²)*d_j, d_j=1/3 or 7/9.
for phase,vals in product((1,I),((Q(2,3),Q(-2),Q(-1,2)),(Q(3,4),Q(-1),Q(0)),(Q(0),Q(-1),Q(-1,2)))):
    r=3;n=6;g=Q(1,10)
    F=s.diag(Q(3,5),Q(-5,13),Q(0));D=s.diag(Q(4,15),Q(12,13)*Q(7,9),Q(1,3))
    G=s.diag(Q(4,3),Q(8,9),Q(4,3));W=G*H(G)
    V=rot(3,0,2,Q(1,4),phase)*rot(3,1,2,Q(1,5),phase)
    L=clean(G*V*s.diag(*vals)*H(V)*H(G));C=clean(L+s.eye(r)-D*(s.eye(r)-F).inv()*H(D))
    B=clean(hblock(C,D,F));U=clean(C+s.eye(r)-D*(s.eye(r)+F).inv()*H(D))
    check(eq(U-L,W),"actual interval difference rational Cholesky")
    check(eq(W,2*(s.eye(r)-D*(s.eye(r)-F**2).inv()*H(D))),"actual forbidden-row Schur identity")
    check(cap(H(D).row_join(F),1-g),"actual complementary row margin")
    check(psd(W-2*g*s.eye(r)) and psd(2*s.eye(r)-W),"actual positive Schur interval width")
    check(inertia(L)[0]==inertia(B-s.eye(n))[0],"actual positive endpoint inertia")
    check(inertia(U)[1]==inertia(B+s.eye(n))[1],"actual negative endpoint inertia")
    p=inertia(L)[0];q=inertia(U)[1]
    y=clamp(vals,p,q);Y=clean(G*V*s.diag(*y)*H(V)*H(G));Yfull=s.diag(Y,s.zeros(r))
    check(psd(Y-L) and psd(U-Y),"actual exact interval signed clamp")
    check(inertia(Y)[:2]==(p,q),"actual optimal independent inertia counts")
    check(cap(B-Yfull,1),"actual full exact Hermitian residual")
    # Tiny perturbation of both endpoints (same W), perturb eigenbasis as well.
    tau=g*g/1000;eta=g/1000; z=Q(1,100000000)
    shift=clean(G*V*s.diag(z,-z,z)*H(V)*H(G)); Lh=clean(L+shift);Uh=clean(U+shift)
    check(cap(Lh-L,tau) and cap(Uh-U,tau),"actual approximate Schur endpoint guards")
    Vh=clean(V*rot(r,0,1,z,phase)*rot(r,1,2,z,1)); Mh=clean(G.inv()*Lh*H(G).inv());ts=list((H(Vh)*Mh*Vh).diagonal());ts=[s.expand(t) for t in ts]
    check(cap(Mh-Vh*s.diag(*ts)*H(Vh),eta),"actual approximate small orthogonal eigenbasis")
    if sum(bool(t>0) for t in ts)>p or sum(bool(t< -1) for t in ts)>q:check(True,"literal approximate wrong-sign extra label")
    yy=clamp(ts,p,q);Yh=clean(G*Vh*s.diag(*yy)*H(Vh)*H(G));
    check(inertia(Yh)[0]<=p and inertia(Yh)[1]<=q,"actual capped inertia despite approximate signs")
    check(psd(Yh-Lh+g*s.eye(r)/4) and psd(Uh-Yh+g*s.eye(r)/4),"actual exact small acceptance tests")
    check(cap(B-s.diag(Yh,s.zeros(r)),1+g),"actual robust full residual")
    # Physical oblique allowable support with redundant columns, exact
    # coefficient factors and sign caps under rectangular congruence.
    P0=rot(n,0,n-1,Q(1,7),phase)*rot(n,1,n-2,Q(1,9),phase)
    A=P0[:,:r+1];A=A.row_join(A[:,0]+2*A[:,-1]);L_A=s.eye(r).col_join(s.zeros(2,r))
    BB=clean(P0*B*H(P0));VV=clean(L_A*G*Vh); X=clean(VV*s.diag(*yy)*H(VV))
    check(eq(A*L_A,P0[:,:r]),"actual retained oblique coefficient basis")
    check(eq(A*X*H(A),P0*s.diag(Yh,s.zeros(r))*H(P0)),"actual physical signed coefficient reconstruction")
    check(inertia(X)[0]<=p and inertia(X)[1]<=q,"actual redundant coefficient inertia")
    check(cap(BB-A*X*H(A),1+g),"actual oblique robust spectral residual")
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
# Actual noncommuting two-sided complex F,D and moment readouts, independently
# compare the fixed polynomial to the exact inverse on rational test matrices.
for phase in (1,I):
    g=Q(1,10);tau=g*g/1000;pp,N,den=cheb(g)
    check(Q(1,1)/(g*sq(den))<=tau,"exact Chebyshev denominator accuracy guard")
    F=M([[Q(1,4),phase*Q(1,15)],[s.conjugate(phase)*Q(1,15),Q(-1,3)]])
    D=M([[Q(1,3),phase*Q(1,7)],[Q(1,5),Q(1,4)]])
    check(cap(F,1) and cap(D,1),"actual normalized moment action caps")
    check(cap(H(D).row_join(F),Q(3,4)),"actual forbidden-row scale")
    C=M([[Q(2),phase*Q(1,5)],[s.conjugate(phase)*Q(1,5),-2]])
    hs=moments(F,D,len(pp))
    for j,Gj in enumerate(hs[:8]):check(eq(Gj,D*F**j*H(D)),"actual literal noncommuting moment recurrence")
    for beta in (Q(3,2),Q(2),Q(5,2)):
        a=1/beta;B=hblock(C,D,F)/beta
        Cm=C/beta;Dm=D/beta;Fm=F/beta
        L=clean(Cm-s.eye(2)+Dm*(s.eye(2)-Fm).inv()*H(Dm));U=clean(Cm+s.eye(2)-Dm*(s.eye(2)+Fm).inv()*H(Dm))
        Lh=clean(Cm-s.eye(2)+a*a*combine(hs,pp,-a));Uh=clean(Cm+s.eye(2)-a*a*combine(hs,pp,a))
        check(cap(Lh-L,tau) and cap(Uh-U,tau),"actual moment-only endpoint error")
        check(psd(Uh-Lh-g*s.eye(2)) and psd(3*s.eye(2)-Uh+Lh),"actual moment interval coercivity")
        check(inertia(L)[0]==inertia(B-s.eye(4))[0] and inertia(U)[1]==inertia(B+s.eye(4))[1],"actual normalized endpoint inertia")
# Entire genuine profile decoder and scale search on a signed Hermitian
# family whose paired two-by-two blocks have explicitly rational eigenvalues.
# Diagonal moment endpoints allow exact small eigensystems without radicals.
n=4;r=2;g=Q(1,20);tau=g*g/1000;pp,N,den=cheb(g)
C=s.zeros(r);D=s.zeros(r);F=s.zeros(r);eigen=[]
for j,(v,w,t) in enumerate(((Q(3),Q(1,4),Q(1,9)),(Q(-2),Q(-1,5),Q(1,10)))):
    S=rot(2,0,1,t);T=clean(S*s.diag(v,w)*H(S));C[j,j]=T[0,0];F[j,j]=T[1,1];D[j,j]=T[0,1];eigen.extend((v,w))
B=hblock(C,D,F);forb2=max(D[j,j]**2+F[j,j]**2 for j in range(r));b0=Q(0)
# certified upper rounded at 1/1000, exact comparison.
for j in range(1,2001):
    if Q(j,1000)**2>=forb2:b0=Q(j,1000);break
check(b0>0 and b0*b0>=(forb2) and b0*b0<=(1+g)**2*forb2,"actual near minimal forbidden upper")
D0=D/b0;F0=F/b0;ms=moments(F0,D0,len(pp)); hp=[tuple(fr(X[j,j]) for X in ms) for j in range(r)];cache={}
def get(beta):
    if beta not in cache:
        a=b0/beta;lo=affine(pp,-a);hi=affine(pp,a);lhs=[];rhs=[]
        for j in range(r):
            x=C[j,j]/beta-1+a*a*sq(sum(z*w for z,w in zip(lo,hp[j])))
            y=C[j,j]/beta+1-a*a*sq(sum(z*w for z,w in zip(hi,hp[j])))
            lhs.append(x);rhs.append(y)
            l0=C[j,j]/beta-1+(D[j,j]/beta)**2/(1-F[j,j]/beta)
            u0=C[j,j]/beta+1-(D[j,j]/beta)**2/(1+F[j,j]/beta)
            check(abs(x-l0)<=tau and abs(y-u0)<=tau,"literal searched moment endpoint approximation")
            check(g<=y-x<=3,"literal searched positive moment interval")
            # Cross-check literal scalar inverse polynomial evaluation.
            check(x==C[j,j]/beta-1+(D[j,j]/beta)**2*horner(pp,1-F[j,j]/beta),"actual moment polynomial vs scalar oracle")
        cache[beta]=(lhs,rhs)
    return cache[beta]
def theta2(p,q):
    plus=sorted((x for x in eigen if x>0),reverse=True);minus=sorted((-x for x in eigen if x<0),reverse=True)
    return max(forb2,plus[p]**2 if p<len(plus) else 0,minus[q]**2 if q<len(minus) else 0)
def trial(beta,p,q,th2):
    if beta<(1+4*g)*b0:
        check(beta**2<(1+8*g)**2*th2,"actual strict complement rejection ledger");return None
    lo,hi=get(beta);W=[y-x for x,y in zip(lo,hi)];ts=[l/w for l,w in zip(lo,W)];yy=clamp(ts,p,q);diag=[w*y for w,y in zip(W,yy)]
    if not all(l-g/4<=y<=u+g/4 for l,y,u in zip(lo,diag,hi)):
        check(beta**2<(1+8*g)**2*th2,"actual strict inertia rejection ledger");return None
    Y=s.diag(*diag)
    check(inertia(Y)[0]<=p and inertia(Y)[1]<=q,"actual searched exact inertia")
    check(cap(B-beta*s.diag(Y,s.zeros(r)),(1+g)*beta),"actual full searched accepted spectral residual")
    check(beta*beta*(1+g)**2>=th2,"actual accepted optimum lower guard")
    return beta*Y
for p,q in ((1,1),(2,0),(0,2),(1,0),(0,1)):
    th2=theta2(p,q);u=Q(12);Y=s.zeros(r);l=u/2; steps=0
    while True:
        ans=trial(l,p,q,th2);steps+=1
        if ans is None:break
        u=l;Y=ans;l=u/2
        assert steps<30
    while u>(1+g)*l:
        a=(l+u)/2;ans=trial(a,p,q,th2)
        if ans is None:l=a
        else:u=a;Y=ans
    check(u<=(1+g)*l and l*l<(1+8*g)**2*th2,"actual final bisection bracket")
    bound2=(1+g)**4*(1+8*g)**2*th2
    res=B-s.diag(Y,s.zeros(r));check(psd(bound2*s.eye(n)-H(res)*res),"actual all-profile final residual ledger")
    check(inertia(Y)[0]<=p and inertia(Y)[1]<=q,"actual final selected profile structure")
check(len(cache)>0,"nonvacuous shared moment decoder calls")
# Exact b0=0 branch, arbitrary signed supported B, one profile may have
# exact zero optimum while another is positive on the same stored C.
for phase in (1,I):
    V=rot(3,0,2,Q(1,5),phase);Qb=V[:,:2];Cbar=s.diag(3,-2);B=clean(Qb*Cbar*H(Qb));A=Qb.row_join(Qb[:,0]);LA=s.eye(2).col_join(s.zeros(1,2));X=clean(LA*Cbar*H(LA))
    check(eq((s.eye(3)-Qb*H(Qb))*B,s.zeros(3)),"actual zero forbidden branch")
    check(eq(A*X*H(A),B) and inertia(X)[:2]==(1,1),"actual exact zero-optimum signed profile")
    check(inertia(Cbar)[1]>0,"same bank positive PSD-profile optimum")
print(json.dumps({"result":"PASS","total":sum(counts.values()),"checks":dict(sorted(counts.items()))},sort_keys=True,indent=2))
