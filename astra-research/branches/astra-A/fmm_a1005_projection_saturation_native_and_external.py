"""Use projected tensor rank saturation to confine individual factor directions."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--profiles',type=int,default=12);p.add_argument('--profile-file',default='FMM-A1003-joint-three-external-koszul-offset0.json');p.add_argument('--tag',default='');a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
H=json.load(open(a.profile_file))
def intvec(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return tuple(int(x*D)for x in v)
def mat(X):
    return sp.Matrix.hstack(*X.columnspace())if any(X)else sp.zeros(X.rows,0)
def syms(X):
    return [[int(v)for v in x]for x in X.tolist()]
def evaldet(M,N,t):
    X=M+t*N;D=math.lcm(*(int(sp.denom(x))for x in X))
    X=X*D
    v=flint.fmpz_mat(syms(X)).det()
    return sp.Rational(int(v),D**X.rows)
def poly_det(M,N,x):
    P=sp.Poly(0,x);c=sp.Poly(1,x);w=[evaldet(M,N,j)for j in range(M.rows+1)]
    for j in range(len(w)):
        P+=w[0]*c;w=[w[i+1]-w[i]for i in range(len(w)-1)];c*=sp.Poly((x-j)/(j+1),x)
    return P
def run(E,H):
    m0=H['unknown'];D=E['cuts'];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+E['helpers'])
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    X=[0]*len(D);Y=[0]*len(D)
    for i,z in enumerate(D):
        Y[i]=sp.zeros(n,1)
        for j,c in zip(z['J'],z['y']):Y[i][j]=c
        X[i]=sum((c*Z[j] for j,c in zip(z['J'],z['y'])),sp.zeros(*Z[0].shape))
    out=[];cache={}
    for m in m0[:a.profiles]:
        if time.monotonic()>deadline:break
        e=18-sum(m);j0=[i for i in range(n)if m[i]]+[n];dims=Z[0].shape
        A={j:[sp.eye(w)for w in dims]for j in j0};logs={j:[] for j in j0};tight=[];conflict=None
        def put(j,B,J):
            nonlocal conflict
            A[j]=[meet(W,V)for W,V in zip(A[j],B)];logs[j].append(J)
            if min(U.cols for U in A[j])<(m[j]if j<n else 1):
                conflict=dict(reason='spaces',group=j,spaces=[U.cols for U in A[j]],tight=logs[j])
        for z in C0[tuple(E['helpers'])]['cuts']:
            J=tuple(z['J']);d=len(J);sup=[i for i in z['sup']if m[i]];cap=sum(m[i]for i in sup)+e
            if z['rank']!=cap or d<2:continue
            for side in range(2):
                k=(J,side)
                if k not in cache:
                    K=[X[i]if side==0 else X[i].T for i in J]
                    U=sp.Matrix.hstack(*K);r=rk(U)
                    Lp=mat(U);N=U.nullspace()
                    cache[k]=(r,Lp,N)
                r,Lp,N=cache[k]
                if r<cap:continue
                if r>cap:conflict=dict(reason='projected-rank',panel=J,side=side,rank=r,cap=cap);break
                tight.append(k)
                b=dims[1-side]
                for i in sup:
                    f=[Y[j][i]for j in J]
                    Q0=sp.Matrix([list(sum((w*x[j*b:(j+1)*b,:]for j,w in enumerate(f)),sp.zeros(b,1)))for x in N])if N else sp.zeros(0,b)
                    V0=Q0.nullspace();V0=sp.Matrix.hstack(*V0)if V0 else sp.zeros(b,0)
                    B=[Lp,V0]if side==0 else [V0,Lp]
                    put(i,B,k)
                    if conflict:break
                if conflict:break
                # Every outside product must supply a nonzero projected line.
                B=[Lp,sp.eye(dims[1])]if side==0 else [sp.eye(dims[0]),Lp]
                put(n,B,k)
                if conflict:break
                if d!=2 or len(N)<b or not N:continue
                P=sp.Matrix([list(x[:b,:])for x in N]);Q0=sp.Matrix([list(x[b:,:])for x in N])
                if P.cols!=b or Q0.cols!=b:continue
                if rk(Q0)<b:continue
                x=sp.symbols('t');R=None;minors=[]
                for t in (0,-1,1,2,-2,3):
                    M=P+t*Q0
                    rows=list(M.T.rref()[1])
                    if len(rows)<b:continue
                    V1=poly_det(P[rows,:],Q0[rows,:],x)
                    if V1.is_zero:continue
                    R=V1 if R is None else sp.gcd(R,V1)
                    minors.append((rows,str(V1.as_expr())))
                    if R.degree()==0:
                        conflict=dict(reason='external-rank-one-pencil',panel=J,side=side,determinants=minors,
                                      annihilator=[intvec(w)for w in N]);break
                if conflict:break
            if conflict or time.monotonic()>deadline:break
        print(E['helpers'],m,len(tight),conflict,flush=True)
        out.append(dict(helpers=E['helpers'],profile=m,tight=tight,conflict=conflict,
                        final_dims={k:[w.cols for w in V]for k,V in A.items()}))
    return out
out=[]
for E in H:
    if E['helpers']in R:out.extend(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1005-projection-saturation-profiles-offset{a.offset}{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['conflict']is not None for x in out),flush=True)
