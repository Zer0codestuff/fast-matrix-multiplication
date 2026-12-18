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
    def multis(N):
        return [(a,k-a) for k in range(N+1) for a in range(k+1)]
    def series_coeff(terms,l):
        R=[F(0)]*len(I);ux,uy=l;hits=0
        for a,b in terms:
            if a>ux or b>uy:continue
            for c,d in terms:
                x,y=ux-a-c,uy-b-d
                if x<0 or y<0 or (x,y) not in terms:continue
                for r in range(len(w)):
                    F0=[[(j,z) for j,z in enumerate(terms[k][r][h]) if z] for h,k in enumerate(((a,b),(c,d),(x,y)))]
                    for (i,u),(j,v),(k,z) in product(*F0):R[II[i,j,k]]+=w[r]*u*v*z
        return R

    def rat(series):
        N=max(sum(i) for i in series)
        if not any(series.values()):return {(0,0):F(0)},{(0,0):F(1)}
        for e in range(10):
            for d in range(min(e,4)+1):
                f=e-d;rr=multis(d)[1:]
                if len(series)-len(multis(f))<=len(rr)+2:continue
                R=[]
                for a,b in series:
                    if a+b<=f:continue
                    R.append([series.get((a-i,b-j),F(0)) for i,j in rr]+[-series[a,b]])
                for Q in linear_solve(R,len(rr),[]):
                    AA={(0,0):F(1)}|{k:v for k,v in zip(rr,Q) if v}
                    num={};okay=True
                    for a,b in series:
                        q=sum(w*series.get((a-i,b-j),F(0)) for (i,j),w in AA.items())
                        if a+b>f:
                            if q:okay=False;break
                        elif q:num[a,b]=q
                    if okay:return num,AA
    def merge_path(direction):
        terms={(0,0):[A for w0,*A in T1],(1,0):V[direction],(0,1):V[direction+1]};records=[]
        for k in multis(N0):
            if sum(k)<=1:continue
            Q0=series_coeff(terms,k);b0=mat([[-Q0[i]] for i in I0]);o=M*b0
            err=sum(qf(o[i,0])+x!=0 for i,x in enumerate(Q0))
            records.append(dict(order=k,nonzero_residual=err))
            if err:
                print('obstruction',direction,k,err,'sec',round(perf_counter()-t0,1),flush=True);break
            Y=A*b0;E=[F(0)]*N
            for h,i in enumerate(K0):E[i]=qf(Y[h,0])
            terms[k]=[[E[(3*i+j)*n:(3*i+j+1)*n] for j in range(3)] for i in range(len(T1))]
        U0=[]
        for i,j,k in product(range(len(w)),range(3),range(n)):
            R=rat({l:v[i][j][k] for l,v in terms.items()});U0.append(R)
        obj=dict(direction_pair=(direction,direction+1),orders=records,reconstructable_entries=sum(x is not None for x in U0),entries=len(U0))
        print({**obj,'orders':len(records)},'sec',round(perf_counter()-t0,1),flush=True)
        if all(x is not None for x in U0):
            t,s=symbols('t s')
            def q(a):return sum(u*t**i*s**j for (i,j),u in a.items())
            vals=[cancel(q(a)/q(b)) for a,b in U0]
            Q2=defaultdict(list)
            for i in range(len(w)):
                R=[vals[(3*i+j)*n:(3*i+j+1)*n] for j in range(3)]
                for h,k,v in I:
                    x=w[i]*R[0][h]*R[1][k]*R[2][v]
                    if x:Q2[h,k,v].append(x)
            targets=series_coeff(terms,(0,0));bad=[]
            for l,k in enumerate(I):
                if cancel(sum(Q2[k],F(0))-targets[l]):bad.append(k)
            obj['exact_rational_residual']=len(bad)
            print('rational verification',len(bad),flush=True)
            if not bad:
                obj['rational_factors']=[[list(map(str,vals[(3*i+j)*n:(3*i+j+1)*n])) for j in range(3)] for i in range(len(w))]
        return obj
    out=list(map(merge_path,(0,2)))
    (HERE/'abstract-projected-triangle-bivariate-rational-paths.json').write_text(json.dumps(out,indent=2))
if __name__=='__main__':run(int(__import__('sys').argv[1]))
