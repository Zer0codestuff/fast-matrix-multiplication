#!/usr/bin/env python3
"""Actual reset deflation and local block factorization; exact fixed-grid tests."""
from pathlib import Path
src=Path(__file__).with_name("verify.py").read_text()
base=src.split("rng=random.Random(202612251409)",1)[0]
assert base.count("BITS=640")==1
# Two concrete logarithmic-order word schedules for two target widths.
# The analytic uniform constant is not optimized by these finite fixtures.
out={}
for logtol,DIMLOG in ((9,4),(13,4)):
    ns={}
    exec(compile(base.replace("BITS=640",f"BITS={32*(logtol+DIMLOG)}"),"base-fixed-grid","exec"),ns)
    extra=r'''
def reset(H):
    n=H.n
    P=Mat.eye(n).ax(sign(H,F(1,2),F(1,4))).scale(F(1,2)).sym()
    r=nearint(P.tr())
    assert 0<=r<=n
    C['local_reference_resets']+=1
    if r==0:return Mat(n,0)
    if r==n:return Mat.eye(n)
    k=n//2
    A=P.subblock(0,k,0,k);B=P.subblock(k,n,k,n)
    t,g=empty(bd(A,Mat.eye(n-k).ax(B,-1)),F(3,8),F(5,8))
    E=Mat.eye(k).ax(sign(A,t,g)).scale(F(1,2)).sym()
    G=Mat.eye(n-k).ax(sign(B,1-t,g)).scale(F(1,2)).sym()
    X,Y=reset(E),reset(G)
    assert X.n+Y.n==r
    C['reset_rank_equalities']+=1
    return polar(P.mm(bd(X,Y)))

def truthM(A):
    return [[F(x,S) for x in row] for row in A.r],[[F(A.gi(a,b),S) for b in range(A.n)] for a in range(A.m)]

def blockerr2(Q,H,target_r,target_i):
    # Literal unrounded rational Q H Q*.
    Xr=[[sum(Q.r[a][z]*H.r[z][b]-Q.gi(a,z)*H.gi(z,b) for z in range(Q.n)) for b in range(H.n)] for a in range(Q.m)]
    Xi=[[sum(Q.r[a][z]*H.gi(z,b)+Q.gi(a,z)*H.r[z][b] for z in range(Q.n)) for b in range(H.n)] for a in range(Q.m)]
    err=F(0)
    for a in range(Q.m):
        for b in range(Q.m):
            x=F(sum(Xr[a][z]*Q.r[b][z]+Xi[a][z]*Q.gi(b,z) for z in range(Q.n)),S**3)-target_r[a][b]
            y=F(sum(Xi[a][z]*Q.r[b][z]-Xr[a][z]*Q.gi(b,z) for z in range(Q.n)),S**3)-target_i[a][b]
            err+=x*x+y*y
    return err

def finite_local(H,s):
    n=H.n;C['local_spectral_nodes']+=1
    if n==0:return Mat(0,0),[],[],[]
    if n==1:return Mat.eye(1),[H.tr()],[1],[H]
    mu=median(H,s)
    u,gu=empty(H,mu-s/2,mu-s/4)
    v,gv=empty(H,mu+s/4,mu+s/2)
    I=Mat.eye(n)
    PL=I.ax(sign(H,u,gu),-1).scale(F(1,2)).sym()
    PR=I.ax(sign(H,v,gv)).scale(F(1,2)).sym()
    PC=I.ax(PL,-1).ax(PR,-1).sym()
    QL,QC,QR=reset(PL),reset(PC),reset(PR)
    assert QL.n+QC.n+QR.n==n and QC.n>0 and max(QL.n,QR.n)<=n//2
    U=hs(QL,QC,QR)
    L=QL.adj().mm(H).mm(QL).sym()
    T=QC.adj().mm(H).mm(QC).sym()
    R=QR.adj().mm(H).mm(QR).sym()
    assert blockerr2(U,bd(bd(L,T),R),*truthM(H))<=F(1,10**18)
    C['actual_local_block_backward_checks']+=1
    if QL.n:
        VL,dl,gl,cl=finite_local(L,s);QL=QL.mm(VL)
    else:dl,gl,cl=[],[],[]
    if QR.n:
        VR,dr,gr,cr=finite_local(R,s);QR=QR.mm(VR)
    else:dr,gr,cr=[],[],[]
    return hs(QL,QC,QR),dl+[mu]*QC.n+dr,gl+[QC.n]+gr,cl+[T]+cr

rng=random.Random(999123+LOGTOL)
s=F(1,1<<LOGTOL)
# Reset on spectral-near projectors which are not themselves idempotent.
for n,r in ((3,1),(4,2),(5,4),(7,3),(9,2)):
    Q=ortho(n,rng);ph=[rng.randrange(4) for _ in range(n)]
    P=truthdiag(Q,[(F(j<r),F(0)) for j in range(n)],ph)
    Hp=truthdiag(Q,[(F(63,64) if j<r else F(1,128),F(0)) for j in range(n)],ph)
    Y=reset(from_truth(*Hp))
    checkbasis(Y,r,P)
    C['nonidempotent_reference_tests']+=1
# A noncommuting approximate projector perturbation (aligning error only).
for n,r in ((4,1),(6,3),(8,4)):
    Q=ortho(n,rng)
    P=truthdiag(Q,[(F(j<r),F(0)) for j in range(n)])
    A=[[x for x in row] for row in P[0]]
    A[0][n-1]+=F(1,512);A[n-1][0]+=F(1,512)
    Y=reset(from_truth(A,P[1]))
    assert Y.n==r
    assert orth2(Y)<=F(1,10**18)
    assert recon2(Y,Y,[(F(1),F(0))]*r,*P)<=F(1,10000)
    C['noncommuting_reference_perturbations']+=1
# Full local recursion, retained center blocks and exact original cluster projectors.
for n in (3,4,5,7,9,12):
    Q=ortho(n,rng,3)
    for typ in range(2):
        if typ==0:ev=[F(2*j-n,2*n) for j in range(n)]
        else:ev=[F((j%3)*2-2,4)+F(j,1<<90) for j in range(n)]
        ph=[rng.randrange(4) for _ in range(n)] if (n+typ)%2==0 else None
        A=truthdiag(Q,[(x,F(0)) for x in ev],ph)
        Y,d,groups,blocks=finite_local(from_truth(*A),s)
        assert Y.n==n and sum(groups)==n
        assert orth2(Y)<=F(1,10**16)
        assert recon2(Y,Y,[(x,F(0)) for x in d],*A)<=F(1,1000)
        assert all(abs(a-b)<=s for a,b in zip(sorted(ev),sorted(d)))
        T=blocks[0]
        for Z in blocks[1:]:T=bd(T,Z)
        assert blockerr2(Y,T,*A)<=F(1,10**16)
        C['retained_global_block_factorizations']+=1
        # The actual groups are ordered; use exact original spectral labels only
        # to check their forward projectors and separation, not in computation.
        order=sorted(range(n),key=lambda j:ev[j])
        at=0
        for g in groups:
            assert max(ev[j] for j in order[at:at+g])-min(ev[j] for j in order[at:at+g])<=2*s
            if at:assert ev[order[at-1]]<ev[order[at]]
            idx=set(order[at:at+g])
            P=truthdiag(Q,[(F(j in idx),F(0)) for j in range(n)],ph)
            W=Y.subblock(0,n,at,at+g)
            assert recon2(W,W,[(F(1),F(0))]*g,*P)<=F(1,10**12)
            C['exact_forward_cluster_projectors']+=1
            at+=g
        C['reset_full_diagonalizations']+=1
        C['reset_complex_diagonalizations']+=int(ph is not None)
'''
    ns["LOGTOL"]=logtol
    exec(compile(extra,"linear-reset","exec"),ns)
    out[str(logtol)]={"fixed_grid_bits":ns["BITS"],**dict(sorted(ns["C"].items()))}
print(ns["json"].dumps(out,indent=2,sort_keys=True))
