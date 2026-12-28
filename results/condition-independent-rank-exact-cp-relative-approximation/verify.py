#!/usr/bin/env python3
"""Exact finite controls: actual CP flattenings, nonorthogonal banks and power."""
import itertools as it
import json
import random
import sympy as S
from collections import Counter
rng=random.Random(8261)
counts=Counter()

def ck(name,b):
    assert b, name
    counts[name]+=1

def inds(ds): return list(it.product(*(range(v) for v in ds)))
def unfold(a,ds,j):
    rest=inds(ds[:j]+ds[j+1:])
    return S.Matrix(ds[j],len(rest),lambda i,l:a[rest[l][:j]+(i,)+rest[l][j:]])
def mode(a,ds,j,M):
    out=ds[:j]+(M.rows,)+ds[j+1:]
    return ({idx:sum(M[idx[j],v]*a[idx[:j]+(v,)+idx[j+1:]] for v in range(ds[j])) for idx in inds(out)},out)
def multi(a,ds,Ms):
    for j,M in enumerate(Ms): a,ds=mode(a,ds,j,M)
    return a,ds
def cp(fs):
    ds=tuple(F.rows for F in fs); k=fs[0].cols
    return {i:sum(S.prod(F[i[j],a] for j,F in enumerate(fs)) for a in range(k)) for i in inds(ds)}
def sub(a,b): return {k:a[k]-b[k] for k in a}
def dot(a,b): return sum(a[k]*b[k] for k in a)
def sq(a): return dot(a,a)
def irm(m,n):return S.Matrix(m,n,[rng.randrange(-3,4) for _ in range(m*n)])
def basis(M):
    cols=M.columnspace()
    return S.Matrix.hstack(*cols) if cols else S.zeros(M.rows,0)
def proj(Y): return Y*(Y.T*Y).inv()*Y.T if Y.cols else S.zeros(Y.rows)
def gramranktest(M,k):
    B=S.zeros(M.rows,0)
    for i in range(M.cols):
        a=M[:,i]
        G=B.T*B
        u=B.T*a
        residual=(a.T*a)[0] - ((u.T*G.inv()*u)[0] if B.cols else 0)
        ck('exact_nonnegative_gram_residual',residual>=0)
        if residual:
            B=B.row_join(a)
            if B.cols>k: break
    return B

# Physical simultaneous projection and Gram/core objective.
for trial in range(24):
    ds=(3,3,2) if trial%3 else (3,2,2,2)
    d=len(ds); k=1+trial%2
    A={i:S.Integer(rng.randrange(-3,4)) for i in inds(ds)}
    Fs=[irm(n,k) for n in ds]; B=cp(Fs)
    Ys=[basis(irm(n,1+(trial+j)%min(2,n))) for j,n in enumerate(ds)]
    Ps=list(map(proj,Ys)); Id=[S.eye(n) for n in ds]
    PB,_=multi(B,ds,Ps)
    ck('physical_cp_project',PB==cp([P*F for P,F in zip(Ps,Fs)]))
    PA,_=multi(A,ds,Ps)
    EA=[];EB=[]
    for j in range(d):
        Es=Ps[:j]+[Id[j]-Ps[j]]+Id[j+1:]
        a,_=multi(A,ds,Es); b,_=multi(B,ds,Es)
        EA.append(a);EB.append(b)
        ck('physical_projected_cp_rank',unfold(b,ds,j).rank()<=k)
        # Exact safe upper to top-k spectral sum using Frobenius or rank-k
        # minor when the excluded projection has rank <=k.
        M=unfold(a,ds,j)
        N=(Id[j]-Ps[j])*unfold(A,ds,j)
        X=N*N.T-M*M.T
        ck('physical_contraction_psd',all(v>=0 for v in X.berkowitz_minors()) if X.rows==1 else all(X.extract(J,J).det()>=0 for t in range(1,X.rows+1) for J in it.combinations(range(X.rows),t)))
        ck('per_mode_exact_spectral_bound_proxy',sq(a)-sq(sub(a,b))<=sum(x*x for x in M))
        ck('physical_rank_test',gramranktest(unfold(A,ds,j),k).cols==min(k+1,unfold(A,ds,j).rank()))
    ck('disjoint_projection_decomposition',all(PA[i]+sum(a[i] for a in EA)==A[i] for i in A))
    ck('disjoint_projection_orthogonality',all(dot(a,b)==0 for j,a in enumerate(EA) for b in EA[:j]+[PA]))
    ck('exact_error_difference',sq(sub(A,PB))-sq(sub(A,B))==sum(sq(a)-sq(sub(a,b)) for a,b in zip(EA,EB)))
    Xs=[irm(Y.cols,k) for Y in Ys]
    C=cp(Xs);T,cds=multi(A,ds,[Y.T for Y in Ys])
    GC,_=multi(C,cds,[Y.T*Y for Y in Ys])
    Z=cp([Y*X for Y,X in zip(Ys,Xs)])
    ck('literal_nonorthogonal_core_objective',sq(A)-2*dot(T,C)+dot(C,GC)==sq(sub(A,Z)))

# Integer power banks, exact rational span/projector and direct Gram conditions.
for n,m,r in [(4,5,1),(4,6,2),(5,7,3)]:
    for trial in range(10):
        M=irm(n,r)*irm(r,m)
        O=S.Matrix(m,2*r,[rng.choice([-1,1]) for _ in range(m*2*r)])
        Y=M*O
        for q in range(3):
            ck('actual_power_bank',Y==(M*M.T)**q*M*O)
            P=proj(basis(Y))
            ck('actual_integer_power_projector',P*P==P and P==P.T)
            if Y.rank()==M.rank():
                ck('full_low_rank_exact_recovery',(S.eye(n)-P)*M==S.zeros(n,m))
            Y=M*(M.T*Y)
# Exact fourth moment: nontrivial projected integer signs; rational normalize via
# orthogonal Hadamard columns and enumerate all signs in dimension 4.
V=S.Matrix([[1,1],[1,-1],[-1,1],[-1,-1]])/2
Es=S.zeros(2); fourth=S.Integer(0); ss=[]
for v in it.product([-1,1],repeat=4):
    z=V.T*S.Matrix(v)
    Es+=z*z.T
    fourth+=(z.T*z)[0]**2
    ss.append(z)
ck('literal_sign_covariance',Es/16==S.eye(2))
ck('literal_sign_fourth_bound',fourth/16<=3*2**2)
# 4-wise deterministic cubic family over GF(4) (four labels).
def gf4mul(a,b):
    c=0
    while b:
        if b&1:c^=a
        a<<=1
        if a&4:a^=7
        b>>=1
    return c
patterns=Counter()
for cs in it.product(range(4),repeat=4):
    vals=[]
    for t in range(4):
        v=0
        for c in reversed(cs):v=gf4mul(v,t)^c
        vals.append(v&1)
    patterns[tuple(vals)]+=1
ck('actual_cubic_sign_fourwise',len(patterns)==16 and set(patterns.values())=={16})
# Classical strictly border rank-two W tensor: nonsingular first slice and
# nilpotent slice quotient, impossible simultaneously diagonalizable rank 2.
A={(i,j,k):S.Integer(i+j+k==1) for i,j,k in inds((2,2,2))}
for j in range(3): ck('border_example_exact_mode_rank',unfold(A,(2,2,2),j).rank()==2)
A0=S.Matrix(2,2,lambda i,j:A[i,j,0]); A1=S.Matrix(2,2,lambda i,j:A[i,j,1])
J=A1*A0.inv()
ck('strict_border_not_rank_two',A0.det()!=0 and J!=S.zeros(2) and J**2==S.zeros(2))
for q in range(1,10):
    t=S.Rational(1,2**q)
    cols=[S.Matrix([[1,1],[t,0]]) for _ in range(3)]
    cols[0][:,0]=cols[0][:,0]/t
    cols[0][:,1]=-cols[0][:,1]/t
    Z=cp(cols)
    ck('actual_border_two_path',sq(sub(A,Z))==3*t**2+t**4)
print(json.dumps({'exact_controls':dict(sorted(counts.items())),'total':sum(counts.values()),'seed':8261},sort_keys=True,indent=2))
