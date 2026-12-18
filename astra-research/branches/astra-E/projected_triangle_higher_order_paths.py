"""Form exact higher-order CP deformation arcs and seek rational reconstruction."""
from collections import defaultdict,Counter
from fractions import Fraction as F
from itertools import product,combinations_with_replacement
from pathlib import Path
from time import perf_counter
import json
from sympy import symbols,Poly,QQ,cancel
from flint import fmpq,fmpq_mat
from verify_abstract_triangle_packet_ranks import abstract
from scout_edge_plus_anchored_triangles import tangent
from orbit_dependency_transport import recon
from obstruction_collision_packet_ranks import P,basis
from solve_mixed_tangent_paths import coefficients,clean_gauges
from solve_E20_four_parameter_edge_family import linear_solve
HERE=Path(__file__).resolve().parent

def mat(A):return fmpq_mat([[fmpq(x.numerator,x.denominator) if isinstance(x,F) else fmpq(x) for x in q] for q in A])
def qf(x):return F(int(x.numerator),int(x.denominator))

def rational(series):
    for n in range(13):
        for d in range(min(n,6)+1):
            t=n-d
            if len(series)-t<=d+2:continue
            R=[]
            for j in range(t+1,len(series)):
                R.append([series[j-k] if j>=k else F(0) for k in range(1,d+1)]+[-series[j]])
            for y in linear_solve(R,d,[]):
                a=[F(1),*y];b=[sum(a[k]*series[j-k] for k in range(min(j,d)+1)) for j in range(t+1)]
                if all(sum(a[k]*series[j-k] for k in range(min(j,d)+1))==(b[j] if j<=t else 0) for j in range(len(series))):return b,a

def run(N0):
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
    w=[q[0] for q in T1]
    for i,(w0,*A) in enumerate(T1):
        for j,h in product(range(3),range(n)):
            b,c=(j+1)%3,(j+2)%3;idx=(i*3+j)*n+h;U=[0,0,0];U[j]=h
            for u,v in product(range(n),repeat=2):
                U[b]=u;U[c]=v;J[II[tuple(U)]][idx]=w0*A[b][u]*A[c][v]
    def ev(k):return k.numerator*pow(k.denominator,-1,P)%P
    Z=list(map(list,J));I0=basis([[ev(v) for v in U] for U in Z]);K0=basis([[ev(Z[i][j]) for i in I0] for j in range(N)])
    A=mat([[Z[i][k] for k in K0] for i in I0]).inv();C=mat([[z[k] for k in K0] for z in Z]);M=C*A
    assert M*mat([Z[i] for i in I0])==mat(Z)
    def series_coeff(terms,l):
        R=[F(0)]*len(I)
        for ia in range(min(l,len(terms)-1)+1):
            for ib in range(min(l-ia,len(terms)-1)+1):
                ic=l-ia-ib
                if ic>=len(terms):continue
                for r in range(len(w)):
                    F0=[[(j,x) for j,x in enumerate(terms[k][r][h]) if x] for h,k in enumerate((ia,ib,ic))]
                    for (a,x),(b,y),(c,z) in product(*F0):R[II[a,b,c]]+=w[r]*x*y*z
        return R
    out=[]
    for direction,U in enumerate(V):
        terms=[[A for w0,*A in T1],U];records=[]
        for k in range(2,N0+1):
            Q0=series_coeff(terms,k);b0=mat([[-Q0[i]] for i in I0]);o=M*b0
            err=sum(qf(o[i,0])+x!=0 for i,x in enumerate(Q0))
            records.append(dict(order=k,nonzero_residual=err))
            if err:
                print('obstruction',direction,k,err,'sec',round(perf_counter()-t0,1),flush=True);break
            Y=A*b0;E=[F(0)]*N
            for h,i in enumerate(K0):E[i]=qf(Y[h,0])
            terms.append([[E[(3*i+j)*n:(3*i+j+1)*n] for j in range(3)] for i in range(len(T1))])
        U0=[]
        for i,j,k in product(range(len(w)),range(3),range(n)):
            R=rational([v[i][j][k] for v in terms]);U0.append(R)
        obj=dict(direction=direction,orders=records,reconstructable_entries=sum(x is not None for x in U0),entries=len(U0))
        out.append(obj);print({**obj,'orders':len(records)},'sec',round(perf_counter()-t0,1),flush=True)
        if all(x is not None for x in U0):
            t=symbols('t')
            def q(a):return sum(u*t**i for i,u in enumerate(a))
            vals=[cancel(q(a)/q(b)) for a,b in U0]
            Q2=defaultdict(list)
            for i in range(len(w)):
                R=[vals[(3*i+j)*n:(3*i+j+1)*n] for j in range(3)]
                for h,k,v in I:
                    x=w[i]*R[0][h]*R[1][k]*R[2][v]
                    if x:Q2[h,k,v].append(x)
            targets=series_coeff(terms,0);bad=[]
            for l,k in enumerate(I):
                if cancel(sum(Q2[k],F(0))-targets[l]):bad.append(k)
            obj['exact_rational_residual']=len(bad)
            print('rational verification',len(bad),flush=True)
            if not bad:
                obj['rational_factors']=[[list(map(str,vals[(3*i+j)*n:(3*i+j+1)*n])) for j in range(3)] for i in range(len(w))]
    (HERE/'abstract-projected-triangle-higher-order-paths.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
