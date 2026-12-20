"""Independent Kronecker replay of exact visible-branch obstructions."""
import argparse,collections,glob,itertools,json,math,time
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--tag',required=True);p.add_argument('--seconds',type=int,default=80);p.add_argument('--branch-start',type=int,default=0);a=p.parse_args()
deadline=time.monotonic()+a.seconds
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1015-visible-exterior-branches-offset0.json'))
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))}
def ident(z):return tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])
P={}
for f in glob.glob('FMM-A1020-fast-joint-middle-direction-*.json'):
 for z in json.load(open(f)):
    if z.get('subchart') is None and (z['proof'] or ident(z) not in P):P[ident(z)]=z
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def meet(X,Y):
    B=st(Y.T.nullspace(),Y.rows).T*X
    return X*st(B.nullspace(),B.cols)
def check(e):
    z=P[ident(e)];m=e['profile'];h=e['helpers'];HO=H[tuple(h),tuple(m)];I0=I+h;E=D0[tuple(h)]
    F0=[sp.Matrix([F[k][i]for i in I0])for k in 'uvw'];F0=[f[:,list(f.rref()[1])]for f in F0];L=E['lines'];n=len(L)
    Fb=st([read(q)for q in HO['quotient_functionals']],F0[1].cols).T
    A={j:[read(B[0]),sp.Matrix(L[j]),read(B[1])]for k,B in e['native_bases'].items()for j in [int(k)]}
    for i,B in enumerate(e['external_bases']):A[n+i]=list(map(read,B))
    U=[m[i]if i<n else 1 for i in range(n+len(e['external_bases']))]
    def t_flat(B,k):
        opp=2-2*k;side=2*k;D=F0[side].cols
        P0=F0[1]*B.T
        Z=sp.zeros(D,B.rows*F0[opp].cols)
        for j in range(len(I0)):
            Z+=F0[side][j,:].T*sp.kronecker_product(P0[j,:],F0[opp][j,:])
        return Z
    outcome=None
    for i,w in enumerate(z['records']):
        if time.monotonic()>deadline:break
        B=read(w['panel']);k=w['side'];a0=2*k;b0=2-a0
        T=t_flat(B,k);cap=sum(U[j]for j,R in A.items()if any(B*R[1]))
        assert cap==w['cap'] and T.rank()==cap
        fresh=st(T.columnspace(),T.rows);N=st(T.nullspace(),T.cols).T
        active=[j for j,R in A.items()if any(B*R[1])]
        assert active==w['active']
        for j in active:
            A[j][a0]=meet(A[j][a0],fresh)
            if A[j][a0].cols<U[j]:outcome=('outside-zero-factor'if j>=n else 'native-dimension',j,a0,i);break
            if A[j][1].cols==1:
                P1=sp.kronecker_product(B*A[j][1],sp.eye(T.cols//B.rows))
                Q=N*P1
                A[j][b0]=meet(A[j][b0],st(Q.nullspace(),Q.cols))
                if A[j][b0].cols<U[j]:outcome=('outside-zero-factor'if j>=n else 'native-dimension',j,b0,i);break
            elif A[j][b0].cols==1:
                P1=sp.kronecker_product(B,A[j][b0]);Q=N*P1
                A[j][1]=meet(A[j][1],st(Q.nullspace(),Q.cols))
                if A[j][1].cols<U[j]:outcome=('outside-zero-factor'if j>=n else 'native-dimension',j,1,i);break
            if j>=n and e['external_modes'][j-n]=='visible'and not any(Fb*A[j][1]):
                outcome=('visible-became-invisible',j,1,i);break
        if outcome:break
    C0=z['proof']
    if C0 is None:
        assert outcome is None
        for j,W0 in z['final'].items():
            for U,V in zip(A[int(j)],map(read,W0)):
                assert U.row_join(V).rank()==U.cols==V.cols
        ok=True;reason='verified-spaces'
    elif C0['reason']=='propagated-rank' and outcome is None:
        B=read(C0['panel']);cap=sum(U[j]for j,R in A.items()if any(B*R[1]))
        rk=t_flat(B,C0['side']).rank();assert rk>=C0['rank']>cap==C0['cap'];ok=True
        reason=C0['reason']
    else:
        ok=outcome is not None and (outcome[0],outcome[1],outcome[3])==(C0['reason'],C0['group'],C0['record'])
        assert ok;reason=C0['reason']
    return dict(helpers=h,profile=m,visible_distribution=e['visible_distribution'],verified=ok,reason=reason,records_used=len(z['records']))
out=[]
for e in [z for z in C if ident(z)in P][a.branch_start:]:
    if time.monotonic()>deadline:break
    if ident(e)not in P:continue
    V=check(e);out.append(V);print(V,flush=True)
with Path(f'FMM-A1026-independent-middle-spaces-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)
