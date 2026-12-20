"""Joint projected dyad equations on the same visible middle factors."""
import argparse,collections,glob,itertools,json,math,random,time
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import flint,sympy as sp,z3
p=argparse.ArgumentParser();p.add_argument('--offset',type=int,default=0);p.add_argument('--limit',type=int,default=10)
p.add_argument('--seconds',type=int,default=75);p.add_argument('--tag',required=True);p.add_argument('--branch-start',type=int,default=0);p.add_argument('--panels',type=int,default=600);p.add_argument('--input',default='FMM-A1015-visible-exterior-branches-offset0.json');a=p.parse_args()
deadline=time.monotonic()+a.seconds;rng=random.Random(277173)
s=Path('fmm_a951_helper_moving_tangent_atlas.py').read_text();exec(s[s.index("F=json.load"):s.index('out=[];witness=None;')])
s=Path('fmm_a974_two_external_cocircuit_occupancy.py').read_text();exec(s[s.index('def rk('):s.index('def run(')])
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C0={tuple(z['helpers']):z for z in json.load(open('FMM-A1002-projection-koszul-cuts-e3-offset0.json'))}
H={ (tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))}
C=json.load(open(a.input))
P={(tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])):z
   for f in glob.glob('FMM-A1017-maximal-conditioned-projections-*.json')for z in json.load(open(f))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def record(M):
    return [[str(x)for x in r]for r in M.tolist()]
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def run(e):
    m=e['profile'];h=e['helpers'];E=D0[tuple(h)];V0=H[tuple(h),tuple(m)];ax=E['axis'];u,v=[k for k in range(3)if k!=ax];T=compact(I+h)
    L=[tuple(x)for x in E['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    W=sp.Matrix(L);assert W.rank()==W.cols
    Z=[sp.zeros(len(T[0][u]),len(T[0][v]))for j in L]
    for t in T:
        v0=list(t[ax]);f=math.gcd(*v0)*(1 if next(x for x in v0 if x)>0 else -1)
        Z[S[tuple(x//f for x in v0)]]+=f*sp.Matrix(t[u])*sp.Matrix(t[v]).T
    X=[dict(zip(p['J'],p['y']))for p in E['cuts']]
    Q=sp.Matrix.hstack(*[W.gauss_jordan_solve(sp.Matrix([p.get(i,0)for i in range(n)]))[0]for p in X]).T
    A={j:[read(B[0]),sp.Matrix(L[j]),read(B[1])]for k,B in e['native_bases'].items()for j in [int(k)]}
    for i,B in enumerate(e['external_bases']):A[n+i]=list(map(read,B))
    U=[m[i]if i<n else 1 for i in range(n+len(e['external_bases']))]
    VQ=sp.Matrix.hstack(*[read(q)for q in V0['quotient_functionals']]).T
    J0=[Q[list(z['J']),:]for z in C0[tuple(h)]['cuts'] if len(z['J'])<=3]
    J0+=[Q[i,:]for i in range(Q.rows)]
    eP=P.get((tuple(h),tuple(m),tuple(e['visible_distribution'])),{})
    J0+=[read(p['projection'])for p in eP.get('tight',[])]
    J0=sorted({tuple(tuple(x)for x in B.tolist()):B for B in J0}.values(),key=lambda z:z.rows)
    K0=[];proof=None;cert=[];initial={j:list(z)for j,z in A.items()};du,dv=Z[0].shape
    for Q0 in J0[:a.panels]:
        if time.monotonic()>deadline:break
        W1=Q0*W.T;X0=[sum((x*M for x,M in zip(f,Z)if x),sp.zeros(du,dv))for f in W1.tolist()]
        K0.append((Q0,X0))
    def update(j,axis,B,q):
        nonlocal proof
        A[j][axis]=meet(A[j][axis],B)
        if A[j][axis].cols<U[j]:
            proof=dict(reason='native-dimension'if j<n else 'outside-zero-factor',group=j,axis=axis,rank=A[j][axis].cols,record=q)
        if j>=n and e['external_modes'][j-n]=='visible'and not any(VQ*A[j][1]):
            proof=dict(reason='visible-became-invisible',group=j,record=q)
    C1={};visit=0
    for passes in range(2):
        for z,(P0,X0)in enumerate(K0):
            if time.monotonic()>deadline:break
            active=[j for j,T in A.items()if any(P0*T[1])];cap=sum(U[j]for j in active)
            for k in range(2):
                key=(z,k)
                if key not in C1:
                    X=sp.Matrix.hstack(*[t if k==0 else t.T for t in X0])
                    D=math.lcm(*(int(sp.denom(x))for x in X));X*=D
                    U0=[[int(x)%101 for x in t]for t in X.tolist()]
                    rank=flint.nmod_mat(U0,101).rank()
                    C1[key]=(rank,X,None,None)
                r,X,B,N=C1[key];visit+=1
                if r>cap:proof=dict(reason='propagated-rank',panel=record(P0),side=k,rank=r,cap=cap);break
                if r!=cap:continue
                if B is None:
                    B=st(X.columnspace(),X.rows);N=X.nullspace()
                    C1[key]=(r,X,B,N)
                q=dict(panel=record(P0),side=k,cap=cap,active=active);cert.append(q)
                for j in active:
                    side=2*k;opp=2-side;c=(dv if k==0 else du)
                    update(j,side,B,len(cert)-1)
                    if proof:break
                    Q1=A[j][1]
                    if Q1.cols==1 or j<n:
                        f=P0*Q1[:,0];Y=[]
                        for z0 in N:
                            M=sp.Matrix(P0.rows,c,list(z0))
                            Y.append(list(f.T*M))
                        K=sp.Matrix(Y)if Y else sp.zeros(0,c)
                        update(j,opp,st(K.nullspace(),c),len(cert)-1)
                    elif A[j][opp].cols==1:
                        f=A[j][opp][:,0];Y=[]
                        for z0 in N:
                            M=sp.Matrix(P0.rows,c,list(z0))
                            Y.append(list((M*f).T*P0))
                        K=sp.Matrix(Y)if Y else sp.zeros(0,P0.cols)
                        update(j,1,st(K.nullspace(),P0.cols),len(cert)-1)
                    if proof:break
                if proof:break
            if proof:break
        if proof:break
    print(h,m,e['visible_distribution'],e.get('subchart'),len(cert),visit,proof,flush=True)
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],subchart=e.get('subchart'),visits=visit,proof=proof,
                initial={str(j):[record(v)for v in z]for j,z in initial.items()},records=cert,final={str(j):[record(v)for v in z]for j,z in A.items()})
out=[]
for e in [z for z in C if z['exclusion']is None][a.branch_start:a.branch_start+a.limit]:
    if time.monotonic()>deadline:break
    out.append(run(e))
with Path(f'FMM-A1020-fast-joint-middle-direction-{a.tag}.json').open('x')as file:
    json.dump(out,file,separators=(',',':'));file.write('\n')
print('TOTAL',len(out),sum(x['proof']is not None for x in out),flush=True)
