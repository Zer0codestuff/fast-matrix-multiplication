"""Exact quadratic obstruction on the four nongauge projected triangle tangents."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from pathlib import Path
from time import perf_counter
import json
from sympy import symbols,groebner,factor
from flint import fmpq,fmpq_mat
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
from orbit_dependency_transport import recon
from obstruction_collision_packet_ranks import P,basis
from solve_mixed_tangent_paths import coefficients,clean_gauges
from rankone_slice_locus_packets import exact_rows
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])
def qf(x):return F(int(x.numerator),int(x.denominator))

def run():
    t0=perf_counter();T0=abstract(3);X=list(product(range(4),__import__('itertools').permutations(range(3),2)));Y=[tuple(sorted(e)) for b,e in X];Q=tuple(sorted(set(Y)))
    V0={e for e in ((0,1),(1,2),(2,0))};T=[]
    for w,V in T0:
        if not all(X[i][1] in V0 for U in V for i,c in U):continue
        A=[tuple((i,c) for i,c in U if Y[i]!=Q[j]) for j,U in enumerate(V)]
        if all(A):T.append((w,A))
    B,Tc=tangent(T,scaled=True);dims=B['shape'];m=sum(dims);n=max(dims);assert dims==[6,6,6] and len(T)==8
    T1=[]
    for w,*U in Tc:
        V=[]
        for W in U:
            A=dict(W);V.append(tuple(A.get(i,0) for i in range(n)))
        T1.append((w,*V))
    V=[]
    for J in B['unlifted_proposals']:
        H={i:recon(v,P) for i,v in J};assert all(x is not None for x in H.values());A=[]
        for i,(w,*X0) in enumerate(T1):
            b0=0;U=[]
            for j in range(3):
                U.append(tuple(H.get(i*m+b0+k,F(0))/w if k<dims[j] else F(0) for k in range(n)));b0+=dims[j]
            A.append(U)
        A=clean_gauges(T1,A);r=coefficients(T1,A);assert not r[0];V.append(A)
    assert len(V)==4
    I=list(product(range(n),repeat=3));II={k:i for i,k in enumerate(I)};N=len(T1)*3*n;J=[[F(0)]*N for _ in I]
    for i,(w,*A) in enumerate(T1):
        for j,h in product(range(3),range(n)):
            b,c=(j+1)%3,(j+2)%3;idx=(i*3+j)*n+h;U=[0,0,0];U[j]=h
            for u,v in product(range(n),repeat=2):
                U[b]=u;U[c]=v;J[II[tuple(U)]][idx]=w*A[b][u]*A[c][v]
    def ev(k):return k.numerator*pow(k.denominator,-1,P)%P
    Z=list(map(list,J));I0=basis([[ev(v) for v in U] for U in Z]);K0=basis([[ev(Z[i][j]) for i in I0] for j in range(N)])
    assert len(I0)==len(K0)==124
    A=mat([[Z[i][k] for k in K0] for i in I0]).inv();C=mat([[z[k] for k in K0] for z in Z]);M=C*A
    # Quotient on the image of the Jacobian: verify exact interpolation on all its columns.
    assert M*mat([Z[i] for i in I0])==mat(Z)
    def quad(U,V=None):
        S=[F(0)]*len(I)
        for i,(w,*A) in enumerate(T1):
            for j,k in __import__('itertools').combinations(range(3),2):
                for p in I:
                    H=A[3-j-k][p[3-j-k]]
                    u=U[i][j][p[j]]*U[i][k][p[k]] if V is None else U[i][j][p[j]]*V[i][k][p[k]]+V[i][j][p[j]]*U[i][k][p[k]]
                    if H and u:S[II[p]]+=w*H*u
        return S
    pairs=list(combinations_with_replacement(range(len(V)),2))
    E=[quad(V[i],V[j] if j!=i else None) for i,j in pairs];X0=list(zip(*E));W=mat([X0[i] for i in I0]);D0=mat(X0)-M*W
    Q0=[tuple(qf(D0[i,j]) for j in range(len(pairs))) for i in range(len(I))]
    basis0,_=exact_rows(Q0);s=symbols('a:4');m0=[s[i]*s[j] for i,j in pairs];P0=[sum(x*z for x,z in zip(v,m0)) for v in basis0]
    G0=groebner(P0,*s)
    print('quadratic obstruction rank',len(basis0),'groebner basis',G0,flush=True)
    (HERE/'abstract-projected-triangle-quadratic-obstruction.json').write_text(json.dumps(dict(jacobian_rank=len(I0),nongauge_tangent=len(V),quadratic_rank=len(basis0),
         quadratic_basis=list(map(str,P0)),groebner_basis=list(map(str,G0)),zero_dimensional=G0.is_zero_dimensional,seconds=round(perf_counter()-t0,1)),indent=2))
if __name__=='__main__':run()
