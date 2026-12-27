#!/usr/bin/env python3
"""Exact finite controls: no numerical eigenvalue or tolerance checks."""
from fractions import Fraction as F
import random,json
import sympy as S
rng=random.Random(1837)
R=S.Rational
I=S.I
counts={}
def add(name,n=1): counts[name]=counts.get(name,0)+n
def adj(A):return A.conjugate().T
def simp(A):return A.applyfunc(S.expand)
def norm2(A):return S.expand(S.trace(adj(A)*A))
def tr(A):return S.expand(S.trace(A))
def rank(A):return A.rank()
def proj(A):
    if not A.cols:return S.zeros(A.rows)
    return simp(A*(adj(A)*A).inv()*adj(A))
def cat(cols,d):return S.Matrix.hstack(*cols) if cols else S.zeros(d,0)
def bank(A,inds):return cat([A[:,i] for i in inds],A.rows)
def conserve(A,B):assert simp(A-B)==S.zeros(*A.shape)
# Secular signs, derivative interval, exact partner norm envelopes, giant integer rows.
for m in [1,2,3,5,8,16,32,64,129,130,137,160]:
    for u in [2,3]:
        # actual f(u*t_j) by geometric prefix, each ratio is exact
        lo=[F(0)];hi=[F(0)]
        for h in range(1,m):
            a=F(100**h);b=1/a
            lo.append(lo[-1]+2*a*u/(a*a-u*u))
            hi.append(hi[-1]+2*b*u/(b*b-u*u))
        for j in range(m):
            val=1+F(2*u,1-u*u)+lo[j]+hi[m-1-j]
            assert abs(lo[j]+hi[m-1-j]) < F(1,10)
            assert (val<0 if u==2 else val>0)
            add("actual_secular_endpoint")
    for j in range(m):
        # Normalize the root interval by t_j so there is no approximation.
        # Squares below bound true norm at every u in [2,3].
        larger=sum((F(100**h)*(1/(F(100**h)-3)**2+1/(F(100**h)+2)**2)
                    for h in range(1,j+1)),F(0))
        smaller=sum((F(1,100**h)*(1/(2-F(1,100**h))**2+1/(2+F(1,100**h))**2)
                     for h in range(1,m-j)),F(0))
        upper=1+F(1,9)+larger+smaller
        assert larger<=F(3,99) and smaller<=F(1,99)
        assert upper<2 and F(1,16)/upper>F(1,32)
        add("actual_root_free_partner_mass")
    assert F(3)+2*sum((F(1,100**j) for j in range(m)),F(0))<6
    add("covariance_condition")
    if m>=129:
        assert F(m,16)>8
        add("strict_counterexample_margin")
    # Explicit integer row sums of squares; no factorization.
    L=100**(m-1)
    for j in range(1,m+1):
        a=10**(m-j)
        good=[10**(m-1),10**(m-1),a]
        bad=[10**(m-1)]
        for h in range(m-j,m-1):
            bad.extend([9*10**h,4*10**h,10**h,10**h])
        assert sum(v*v for v in good)==2*L+a*a
        assert sum(v*v for v in bad)==2*L-a*a
        add("actual_integer_row_norm",2)
# Additional actual exact rational bisections + normalization bounds of secular eigenvectors.
for m in [1,2,4,7,10]:
    ts=[F(1,100**j) for j in range(m)]
    for j,t in enumerate(ts):
        f=lambda z:1+sum((2*ti*z/(ti*ti-z*z) for ti in ts),F(0))
        lo,hi=2*t,3*t
        for _ in range(16):
            mid=(lo+hi)/2
            val=f(mid)
            if val==0:lo=hi=mid;break
            if val<0:lo=mid
            else:hi=mid
        assert f(lo)<=0<=f(hi)
        upper=sum((ti/ min(abs(ti-lo),abs(ti-hi))**2+
                   ti/(ti+lo)**2 for ti in ts),F(0))
        mass=t/(t+hi)**2/upper
        assert mass>F(1,32)
        add("isolated_actual_root_mass")
# Generate actual bands in exact physical old/new eigenbases.
# Each 2x2 nontrivial block is a rational diagonal plus rank-one update
# with known rational eigenvalues, rationally orthonormal eigenvectors.
for case in range(14):
    blocks=2+case%2
    d=2*blocks+case%3
    cvals=[];bvals=[]
    U=S.eye(d);V=S.eye(d)
    for j in range(blocks):
        scale=R(2)**((j*3+case)%7-3)
        base=scale*R((case+j)%4,2)
        c=[base,base+scale*R(7,12)]
        b=[base+scale/4,base+scale*R(7,3)]
        conj=I if (case+j)%3==0 else S.Integer(1)
        V[2*j:2*j+2,2*j:2*j+2]=S.Matrix([[R(4,5),R(3,5)],[-conj*R(3,5),conj*R(4,5)]])
        cvals.extend(c);bvals.extend(b)
    for j in range(case%3):
        v=R((j+case)%4);cvals.append(v);bvals.append(v)
    # Reverse all updates on alternating trials; independent eigencoordinate phases.
    if case%2:
        cvals,bvals=bvals,cvals;U,V=V,U
    C=simp(U*S.diag(*cvals)*adj(U));B=simp(V*S.diag(*bvals)*adj(V))
    conserve(adj(U)*U,S.eye(d));conserve(adj(V)*V,S.eye(d))
    E=C-B;r=rank(E)
    assert r==blocks
    # Apply physical common nontrivial rational orthogonal transformations.
    for j in range(d-1):
        G=S.eye(d);G[j:j+2,j:j+2]=S.Matrix([[R(3,5),R(4,5)],[-R(4,5),R(3,5)]])
        U=simp(G*U);V=simp(G*V)
    C=simp(U*S.diag(*cvals)*adj(U));B=simp(V*S.diag(*bvals)*adj(V));E=C-B
    for k in sorted(set([1, d//2, d-1])):
        old=sorted(range(d),key=lambda j:(-cvals[j],j))
        new=sorted(range(d),key=lambda j:(-bvals[j],j))
        Q0=bank(U,old[:k]);P=simp(Q0*adj(Q0))
        c=bvals[new[k-1]]
        opt=sum(bvals[j] for j in new[k:])
        for eps in [R(1,3), R(1,20)]:
            delta=eps/4
            Hinds=[j for j in range(d) if bvals[j]>(1+delta)*c] if c else [j for j in range(d) if bvals[j]>0]
            Jinds=[j for j in range(d) if bvals[j]>=(1-delta)*c] if c else list(range(d))
            HB=bank(V,Hinds);JB=bank(V,Jinds);H=proj(HB);J=proj(JB)
            a=tr(H*(S.eye(d)-P));b=tr(P*(S.eye(d)-J))
            assert a>=0 and b>=0
            assert len(Hinds)<=k<=len(Jinds)
            Fbank=cat([(Q0*z).applyfunc(S.expand) for z in (adj(HB)*Q0).nullspace()[:k-len(Hinds)]],d)
            assert Fbank.cols==k-len(Hinds)
            P1=H+proj(Fbank)
            choices=list((J*Fbank).columnspace())
            for j in Jinds:
                if j in Hinds:continue
                if len(choices)>=Fbank.cols:break
                current=cat(choices,d)
                if rank(cat(choices+[V[:,j]],d))>current.cols:choices.append(V[:,j])
            assert len(choices)==Fbank.cols
            Q=H+proj(cat(choices,d))
            conserve(Q*Q,Q);assert tr(Q)==k
            conserve(Q*H,H);conserve(J*Q,Q)
            assert norm2(P1-P)==2*a
            assert norm2(Q-P1)<=2*b
            assert norm2(Q-P)<=4*(a+b)
            assert tr(B*(S.eye(d)-Q)) <= (1+eps)*opt
            add("actual_band_construction")
            if c==0:
                assert a<=2*r and b==0
                add("zero_cutoff")
                continue
            # Actual displacement blocks after exceptional label removal.
            for inds1,inds2,flip in [(old[k:],Hinds,False),(old[:k],[j for j in range(d) if j not in Jinds],True)]:
                ok=[i for i in inds1 if (cvals[i]<=c if not flip else cvals[i]>=c)]
                assert len(inds1)-len(ok)<=r
                X=simp(adj(bank(U,ok))*bank(V,inds2))
                EE=simp(adj(bank(U,ok))*E*bank(V,inds2))
                x=[(c-cvals[i] if not flip else cvals[i]-c) for i in ok]
                y=[(bvals[j]-c if not flip else c-bvals[j]) for j in inds2]
                D1=S.diag(*x) if x else S.zeros(0)
                D2=S.diag(*y) if y else S.zeros(0)
                conserve(D1*X+X*D2, -EE if not flip else EE)
                assert rank(EE)<=r
                add("actual_cross_displacement")
                if flip:X=adj(X);D1,D2=D2,D1;x,y=y,x
                if not x or not y:continue
                groups=[([i for i,v in enumerate(x) if v<=delta*c],delta*c/2)]
                lower=delta*c
                while lower<c:
                    groups.append(([i for i,v in enumerate(x) if lower<v<=2*lower],3*lower/2))
                    lower*=2
                for inds,s0 in groups:
                    if not inds:continue
                    Z=X[inds,:];DX=S.diag(*(x[i] for i in inds));DY=S.diag(*y)
                    DL=DX-s0*S.eye(len(inds));DR=(DY+s0*S.eye(len(y))).inv()
                    W=simp(Z+DL*Z*DR)
                    assert rank(W)<=r and max(abs(x[i]-s0) for i in inds)*max(1/(v+s0) for v in y)<=R(1,3)
                    assert norm2(W)<=R(16,9)*r and norm2(Z)<=4*r
                    accum=S.zeros(*Z.shape)
                    term=W
                    for h in range(5):
                        accum=simp(accum+term)
                        term=simp(-DL*term*DR)
                    conserve(Z-accum, -DL**5*Z*DR**5)
                    add("actual_sylvester_geometric")
# Explicit zero rank or kernel cutoff: old/new diagonal cases, rank removal and true zero cost.
for C,B,k in [(S.diag(4,1,0,0),S.diag(4,0,0,0),2),(S.diag(1,0,0),S.diag(0,0,1),2),(S.zeros(4),S.diag(1,0,0,0),2),(S.diag(1,2,0),S.zeros(3),1)]:
    inds=sorted(range(C.rows),key=lambda j:(-C[j,j],j))[:k]
    P=proj(bank(S.eye(C.rows),inds))
    H=proj(bank(S.eye(C.rows),[j for j in range(B.rows) if B[j,j]>0]))
    r=rank(C-B);a=tr(H*(S.eye(C.rows)-P))
    assert a<=2*r
    if rank(B)<k:
        Fbank=cat([(bank(S.eye(C.rows),inds)*z) for z in (H*bank(S.eye(C.rows),inds)).nullspace()[:k-rank(B)]],C.rows)
        Q=H+proj(Fbank);assert tr(Q)==k
        conserve((S.eye(C.rows)-Q)*B,S.zeros(C.rows))
        assert norm2(Q-P)==2*a
    add("explicit_zero_cutoff")
# Margin and integer clipping for full relative lower law.
for s in [1,2,3,13,129,1000,65536]:
    for r in sorted(set([1,2,max(1,s//3),s,s+1])):
        u=min(r,s)
        for ell in [0,1,2,3,7,16,33,96,129]:
            eps=F(1,1024*100**ell)
            m=min(s//u,ell+1)
            assert 1<=m and u*m<=s
            assert eps<=F(1,1024*100**(m-1))
            assert 2*eps*100**(m-1)<F(1,256)
            assert 2*u*m>=min(s,u*(ell+1))
            add("relative_lower_all_shape")
assert F(2,1)>F(4,3) # sqrt(2)-2/sqrt(3)>0
print(json.dumps({"status":"EXACT_PASS","checks":counts},sort_keys=True,indent=2))
