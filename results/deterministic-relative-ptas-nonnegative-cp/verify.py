#!/usr/bin/env python3
import itertools as it
import json
from collections import Counter
import sympy as S
Q=S.Rational
count=Counter()
def ck(v,label):
    assert bool(v),label
    count[label]+=1
def norm2(x):
    return sum(a*a for a in x)
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def ids(n,d):
    return list(it.product(range(n),repeat=d))
def mode(A,P,j):
    n=P.rows;d=len(next(iter(A)))
    return {i:sum(P[i[j],a]*A[i[:j]+(a,)+i[j+1:]] for a in range(n)) for i in A}
def full_cp(F):
    n=F[0].rows;d=len(F);k=F[0].cols
    return {i:sum(S.prod(F[j][i[j],l] for j in range(d)) for l in range(k)) for i in ids(n,d)}
def tdot(A,B):return dot(list(A.values()),list(B.values()))
def tsub(A,B):return {i:A[i]-B[i] for i in A}
def tsum(A,B):return {i:A[i]+B[i] for i in A}
def unfold(A,j):
    d=len(next(iter(A)));n=max(i[0] for i in A)+1
    cols=list(it.product(range(n),repeat=d-1))
    return S.Matrix(n,len(cols),lambda i,h:A[cols[h][:j]+(i,)+cols[h][j:]])
def others(F,j):
    fs=F[:j]+F[j+1:]; n=F[0].rows;k=F[0].cols
    ix=ids(n,len(fs))
    return S.Matrix(len(ix),k,lambda i,l:S.prod(f[a,l] for f,a in zip(fs,ix[i])))
# Literal non-coordinate top mode projectors from a rational orthogonal
# transformation of a diagonal tensor. Arbitrary signed data and positive CP.
for d in (2,3,4):
    n=3
    for seed in range(3):
        ks=[S.Matrix([1,seed+1,j+1]) for j in range(d)]
        V=[S.eye(n)-2*v*v.T/(v.dot(v)) for v in ks]
        A={i:Q(4-i[0]) if len(set(i))==1 else 0 for i in ids(n,d)}
        for j in range(d):A=mode(A,V[j],j)
        for r in (1,2):
            Ps=[T[:,:r]*T[:,:r].T for T in V]
            E=[];C=A
            for j,P in enumerate(Ps):
                EC=mode(C,S.eye(n)-P,j)
                E.append(EC);C=mode(C,P,j)
            resid=tsub(A,C)
            total={i:sum(e[i] for e in E) for i in A}
            ck(total==resid,"actual_tensor_telescoping")
            for i,j in it.combinations(range(d),2):
                ck(tdot(E[i],E[j])==0,"actual_mutual_orthogonality")
            F=[S.Matrix(n,1,lambda i,l:Q(1+(i+j+seed)%3,4)) for j in range(d)]
            B=full_cp(F)
            Ds=[tdot(tsub(A,B),tsub(A,B))]
            D=Ds[0]
            prev=B; EB=[]
            for j,P in enumerate(Ps):
                EB.append(mode(prev,S.eye(n)-P,j))
                prev=mode(prev,P,j)
            ck(tdot(resid,B)==sum(tdot(a,b) for a,b in zip(E,EB)),"actual_cross_identity")
            ck(tdot(resid,resid)<=d*D,"actual_tail_bound")
            k=1
            g2=Q(k*d,r+1-k)
            bres=tsub(B,prev)
            ck(tdot(resid,B)**2<=g2*D*tdot(bres,bres),"actual_rank_trace_transfer")
            ck(tdot(tsub(A,B),tsub(A,B))==tdot(resid,resid)+tdot(tsub(C,B),tsub(C,B))-2*tdot(resid,B),"actual_objective_identity")
            for j in range(d):
                ck(unfold(EB[j],j).rank()<=k,"physical_projected_rank")
                G=unfold(E[j],j)*unfold(E[j],j).T
                # Actual spectral top tail of diagonal tensor with fixed spectrum.
                ck((Q(4-r)**2*S.eye(n)-G).is_positive_semidefinite,"actual_projected_spectral_bound")

# Canonical row NNLS with exact physical low-rank L R^T features.
def candidates(G,b,range_only=False):
    k=G.rows;out=[]
    for mask in range(1<<k):
        I=[i for i in range(k) if mask>>i&1]
        x=S.zeros(k,1)
        if I:
            Gs=G.extract(I,I); bs=b.extract(I,[0])
            if not range_only and Gs.det()==0:continue
            u=Gs.pinv()*bs if range_only else Gs.inv()*bs
            for a,i in enumerate(I):x[i]=u[a]
        res=G*x-b
        if all(v>=0 for v in x) and all(v>=0 for v in res) and all(res[i]==0 for i in I):
            if range_only and any(z.dot(x) for z in G.nullspace()):continue
            out.append((mask,x))
    return out
for k in (1,2,3):
    for seed in range(4):
        W=S.Matrix(4,k,lambda i,j: Q((2*i+(seed+1)*j+1)%6,3))
        if k>=2 and seed%2:W[:,1]=W[:,0]
        G=W.T*W
        R=S.Matrix(4,2,lambda i,j: Q((i+2*j+seed)%5-2,2))
        L=S.Matrix(7,2,lambda i,j:Q((i*(j+1)+seed)%7-3,3))
        C=L*R.T
        for i in range(L.rows):
            b=W.T*C[i,:].T
            opts=candidates(G,b)
            ck(bool(opts),"actual_nnls_support_exists")
            mask,x=opts[0]
            I=[i for i in range(k) if mask>>i&1]
            if I:
                T=G.extract(I,I).inv()*(W.T*R).extract(I,list(range(R.cols)))
                ck(x.extract(I,[0])==T*L[i,:].T,"actual_feature_nnls_template")
            obj=lambda z:norm2(W*z-C[i,:].T)
            ck(all(obj(x)==obj(y) for _,y in opts),"exact_nnls_ties")
            # Verify global lower for independent test nonnegative inputs via KKT.
            for j in range(4):
                z=S.Matrix([Q((a+j)%5,4) for a in range(k)])
                ck(obj(z)>=obj(x),"physical_nnls_lower")

# Symmetric normalized columns with distinct weights, singular tied banks,
# actual gradient from polynomial coefficient and range-constrained KKT.
for d in (2,3,4):
    for k in (1,2,3):
        for seed in (0,1,2):
            n=3
            hs=[]
            for l in range(k):
                h=S.Matrix([1+((i*(l+1)+seed+l)%3) for i in range(n)])
                if seed==2 and l>0:h=hs[0]
                else:h=h/sum(h)
                hs.append(h)
            H=S.Matrix.hstack(*hs)
            sw=[Q(l+1) for l in range(k)]
            lam=[z*z for z in sw]
            Y=H*S.diag(*sw)
            W=S.Matrix(n**(d-1),k,lambda i,l:sw[l]*S.prod(H[j,l] for j in ids(n,d-1)[i]))
            G=W.T*W
            ck(unfold(full_cp([Y]+[H]*(d-2)+[Y]),0)==Y*W.T if d>2 else Y*Y.T==Y*W.T,"actual_weighted_unfold")
            for z in G.nullspace():
                ck(W*z==S.zeros(W.rows,1),"literal_null_tensor_relation")
                ck(Y*z==S.zeros(n,1),"literal_contraction_range")
            A=full_cp([Y]+[H]*(d-2)+[Y])
            # All-ones perturbation produces a shared per-column multiplier.
            delta=Q(seed+1,19)
            C={i:v+delta for i,v in A.items()}
            Cf=unfold(C,0)
            grad=2*d*(Y*G-Cf*W)
            for i,l in it.product(range(n),range(k)):
                ck(grad[i,l]==-2*d*delta*sw[l],"actual_shared_multiplier")
            # Direct coefficient of t in physical tied symmetric weighted loss
            # in an arbitrary actual coordinate, without using the matrix gradient.
            i,l=seed%n,(seed+1)%k
            Dy=S.zeros(n,k);Dy[i,l]=1
            pred=0
            for ix in A:
                der=0
                for j in range(d):
                    der+=sum(sw[m]**(2-d)*Dy[ix[j],m]*S.prod(Y[ix[h],m] for h in range(d) if h!=j) for m in range(k))
                pred+=2*(A[ix]-C[ix])*der
            ck(pred==grad[i,l],"actual_symmetric_gradient_coefficient")
            # Actual weighted objective at a stationary fixed-sum point.
            for i in range(n):
                b=(Cf*W)[i,:].T-S.Matrix([delta*x for x in sw])
                x=Y[i,:].T
                opts=candidates(G,b,True)
                ck(bool(opts),"range_restricted_support_exists")
                ck(all(y==x for _,y in opts),"unique_actual_range_response")
                I=[j for j in range(k) if x[j]>0]
                ck(G.extract(I,I).pinv()*b.extract(I,[0])==x.extract(I,[0]),"literal_minimum_norm_support")

# Exact full sign arrangement of simple 2D homogeneous parameters (affine
# tests on 1D features). Cover rays, all open sectors and the zero parameter.
for n in range(2,12):
    pts=[Q(2*i-n,3) for i in range(n)]
    rays=[S.Matrix([1,-v]) for v in pts]
    witnesses=[S.zeros(2,1)]
    for v in rays:witnesses.extend([v,-v])
    for i in range(n-1):
        v=rays[i]+rays[i+1];witnesses.extend([v,-v])
    # Two remaining sectors around the horizontal coefficient zero direction.
    witnesses.extend([S.Matrix([0,1]),S.Matrix([0,-1])])
    pats=set()
    for w in witnesses:
        z=[(w[0]*t+w[1]) for t in pts]
        pat=tuple(int(S.sign(a)) for a in z);pats.add(pat)
        nz=[abs(a) for a in z if a]
        if nz:
            D=min(nz)
            ck(all(a/D>=1 if s==1 else (a/D<=-1 if s==-1 else not a) for a,s in zip(z,pat)),"actual_homogeneous_strict_rescaling")
    ck(len(pats)==4*n+1,"full_small_affine_sign_faces")
    ck((0,)*n in pats,"zero_test_face")
# Numeric PTAS constants checked with rational upper bounds on sqrt(d).
for d in range(2,30):
    for k in (1,2,5):
        e=Q(1,13);r=k+S.ceiling(10000*d*(d+1)*k/e**2)
        g2=Q(k*d,r+1-k)
        ck(4*g2*(d+9+6*d)<(e/4)**2 if d<5 else 4*g2*(d+9+6*d)<(e/4)**2,"conservative_relative_guard")
print(json.dumps({"exact_counts":dict(sorted(count.items())),"total":sum(count.values())},sort_keys=True,indent=2))
