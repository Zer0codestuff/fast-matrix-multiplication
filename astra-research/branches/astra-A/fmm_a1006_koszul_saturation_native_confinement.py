"""Exploit additivity at saturated projected Koszul matrix ranks."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=1)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--profiles',type=int,default=12);a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
H=json.load(open('FMM-A1003-joint-three-external-koszul-offset0.json'))
def recipe(d,p):
    U=list(itertools.combinations(range(d),p+1));V=list(itertools.combinations(range(d),p))
    W=[]
    for i,x in enumerate(U):
        for j,y in enumerate(V):
            if all(k in x for k in y):
                c=next(k for k in x if k not in y)
                W.append((i,j,c,(-1)**list(x).index(c)))
    return len(U),len(V),W,math.comb(d-1,p)
def null(A):
    M=flint.fmpz_mat([[int(z)for z in row]for row in A.tolist()]);N,k=M.nullspace()
    return sp.Matrix([[int(N[i,j])for j in range(k)]for i in range(A.cols)])
def mat(X):
    C=X.columnspace()
    return sp.Matrix.hstack(*C)if C else sp.zeros(X.rows,0)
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
        e=18-sum(m);j0=[i for i in range(n)if m[i]];du,dv=Z[0].shape
        A={j:[sp.eye(du),sp.eye(dv)]for j in j0};logs={j:[] for j in j0};tight=[];conflict=None
        for z in C0[tuple(E['helpers'])]['cuts']:
            J=tuple(z['J']);d=len(J);sup=[i for i in z['sup']if m[i]];cap=sum(m[i]for i in sup)+e
            if z['rank']!=cap or not z['method'].startswith('koszul'):continue
            p=int(z['method'][6:]);r0,c0,W0,den=recipe(d,p);key=(J,p)
            if key not in cache:
                K=sp.zeros(r0*du,c0*dv)
                for i,j,c,s in W0:K[i*du:(i+1)*du,j*dv:(j+1)*dv]=s*X[J[c]]
                rr=rk(K)
                cache[key]=(rr,null(K.T),null(K))
            rr,Nu,Nv=cache[key]
            if rr<cap*den:continue
            if rr>cap*den:conflict=dict(reason='koszul-rank',panel=J,rank=rr,cap=cap*den);break
            tight.append(key)
            for i in sup:
                f=[Y[j][i]for j in J]
                P=sp.zeros(r0,c0)
                for j,k,c,s in W0:P[j,k]=s*f[c]
                R=[]
                for b,A0,N0 in ((du,P,Nu),(dv,P.T,Nv)):
                    rows=[]
                    for q in range(N0.cols):
                        U1=sp.Matrix(A0.rows,b,list(N0[:,q]))
                        rows.extend((A0.T*U1).tolist())
                    R.append(null(sp.Matrix(rows)if rows else sp.zeros(0,b)))
                A[i]=[meet(W,V)for W,V in zip(A[i],R)];logs[i].append(key)
                if min(U.cols for U in A[i])<m[i]:
                    conflict=dict(reason='koszul-native-spaces',group=i,spaces=[U.cols for U in A[i]],tight=logs[i]);break
            if conflict or time.monotonic()>deadline:break
        print(E['helpers'],m,len(tight),conflict,flush=True)
        out.append(dict(helpers=E['helpers'],profile=m,tight=tight,conflict=conflict,
                        final_dims={k:[w.cols for w in V]for k,V in A.items()}))
    return out
out=[]
for E in H:
    if E['helpers']in R:out.extend(run(D0[tuple(E['helpers'])],E))
with Path(f'FMM-A1006-koszul-saturation-profiles-offset{a.offset}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['conflict']is not None for x in out),flush=True)
