#!/usr/bin/env python3
"""Exact finite controls for structural consequences; imports original arithmetic."""
import contextlib,io
with contextlib.redirect_stdout(io.StringIO()):
    from verify import *
C.clear()
rng.seed(2612260949)
# Fixed prescribed (possibly indefinite) metric and unique half-power branch.
# A literal close dyadic V is chosen G-selfadjoint so the exact branch is
# independently V^-1; finite binomial series compared to the exact inverse.
for n in range(2,7):
    for cmplx in (False,True):
        for _ in range(3):
            G=dia([Z(F(rng.choice([-1,1])*rng.randint(1,4),4)) for j in range(n)])
            Gi=inverse(G)
            H0=[[Z(F(rng.randint(-2,2),1<<12),F(rng.randint(-2,2),1<<12) if cmplx else 0) for j in range(n)] for k in range(n)]
            K=add(H0,adj(H0))
            # G inverse denominators can be odd; use dyadic G signature in
            # half cases, otherwise use exact rational source control.
            V=add(eye(n),mm(Gi,K)); Vi=inverse(V)
            assert mm(adj(V),G)==mm(G,V)
            Gt=mm(mm(adj(Vi),G),Vi); E=mm(Gi,Gt)
            assert E==mm(Vi,Vi) and fro2(sub(E,eye(n)))<F(1,256)
            assert mm(adj(Vi),mm(G,Vi))==Gt
            F0=sub(E,eye(n)); power=eye(n); acc=eye(n); c=F(1)
            for k in range(1,11):
                c*=F(1,2)-k+1; c/=k
                power=mm(power,F0); acc=add(acc,smul(power,c))
                assert mm(adj(acc),G)==mm(G,acc)
            assert fro2(sub(acc,Vi))<F(1,1<<100)
            assert mm(mm(adj(mm(Vi,V)),G),mm(Vi,V))==G
            C["fixed_metric_exact_root_congruence_cells"]+=n*n
            C["fixed_metric_binomial_terms"]+=10
# Cayley transform exact homogeneous label relation. Both reciprocal conjugate
# and exceptional zero/infinite tags are tested without dividing by labels.
for _ in range(120):
    a=F(rng.randint(-8,8),8); b=F(rng.randint(1,8),8); d=F(rng.randint(1,8),8)
    G=dia([Z(d),Z(-d)]); H=[[Z(d*a),Z(d*b)],[Z(d*b),Z(-d*a)]]
    A=add(H,smul(G,i))
    for sign in (-1,1):
        c=Z(a,sign*b); v=[[Z(1)],[i*sign]]
        assert mm(H,v)==smul(mm(G,v),c)
        u,w=c+i,c-i
        assert mm(sub(smul(A,w),smul(adj(A),u)),v)==zero(2,1)
        uc,wc=c.conj()+i,c.conj()-i
        assert uc==w.conj() and wc==u.conj()
        C["exact_palindromic_homogeneous_labels"]+=1
# Exact selected-coordinate realification: a complex phase can be eliminated
# even with a nontrivial sign and a coordinate not known beforehand.
for n in range(2,8):
    for _ in range(20):
        v=col(random_unitary(n,False),[rng.randrange(n)])
        phase=rng.choice([Z(F(3,5),F(4,5)),Z(F(-4,5),F(3,5)),i,-i])
        u=smul(v,phase); j=max(range(n),key=lambda j:u[j][0].a2())
        mag=abs(v[j][0].r); sign=1 if v[j][0].r>0 else -1
        z=smul(real(smul(u,u[j][0].conj())),F(1)/mag)
        assert z==smul(v,sign)
        C["exact_real_phase_fixed_coordinates"]+=n
# Real similarity -> real Schur -> real QZ: compare literal block masking with
# the exact conceptual upper-triangular factors and actual short rounded outputs.
for n in range(3,9):
    for _ in range(7):
        Q=random_unitary(n,False,small=True); L=random_unitary(n,False,small=True)
        R=eye(n); Rb=eye(n); D=zero(n,n); bid=[0]*n
        for j in range(n):
            R[j][j]=Z(F(rng.randint(2,5),4)); Rb[j][j]=Z(F(rng.randint(2,5),4))
            for k in range(j+1,n):
                R[j][k]=Z(F(rng.randint(-2,2),16)); Rb[j][k]=Z(F(rng.randint(-2,2),16))
        j=0; group=0
        while j<n:
            a=F(rng.randint(-6,6),8); D[j][j]=Z(a); bid[j]=group
            if j+1<n and (j==0 or rng.randrange(2)):
                b=F(rng.randint(2,5),8); D[j+1][j+1]=Z(a); D[j][j+1]=Z(b); D[j+1][j]=Z(-b); bid[j+1]=group
                j+=2
            else:j+=1
            group+=1
        V=mm(Q,R); T=mm(mm(R,D),inverse(R))
        assert mm(mm(V,D),inverse(V))==mm(mm(Q,T),tr(Q))
        # literal upper triangular denominator; numerator block triangular.
        for j in range(n):
            for k in range(n):
                if bid[j]>bid[k]:assert not T[j][k]
        C0=mm(mm(Q,T),tr(Q)); B=mm(mm(L,Rb),tr(Q)); A=mm(B,C0)
        N=mm(Rb,T)
        assert mm(mm(L,N),tr(Q))==A
        for j in range(n):
            for k in range(n):
                if bid[j]>bid[k]:assert not N[j][k]
        # Independent actual short QZ factors, mask to exact structural zeros.
        Qa,La=rndmat(Q,42),rndmat(L,42)
        Ta=rndmat(T,42); Ra=rndmat(Rb,42); Na=mm(Ra,Ta)
        for j in range(n):
            for k in range(n):
                if bid[j]>bid[k]:assert not Ta[j][k] and not Na[j][k]
                if j>k:assert not Ra[j][k]
        assert fro2(sub(A,mm(mm(La,Na),tr(Qa))))<F(1,1<<58)
        assert fro2(sub(B,mm(mm(La,Ra),tr(Qa))))<F(1,1<<58)
        for j in range(n-1):
            if bid[j]!=bid[j+1]:continue
            Rloc=block(Ra,[j,j+1],[j,j+1]); Nloc=block(Na,[j,j+1],[j,j+1])
            K=mm(inverse(Rloc),Nloc)
            trace=(K[0][0]+K[1][1]).r
            det=(K[0][0]*K[1][1]-K[0][1]*K[1][0]).r
            assert trace*trace-4*det<0
            C["actual_real_qz_nonreal_blocks"]+=1
        C["actual_real_qz_cells"]+=2*n*n
        C["actual_real_qz_cases"]+=1
print(json.dumps(dict(sorted(C.items())),indent=2))
