"""Recompute the determinant constraints that cover the invisible-pair subcharts."""
import argparse,collections,itertools,json,math,time
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--tag',required=True);p.add_argument('--seconds',type=int,default=80);a=p.parse_args()
deadline=time.monotonic()+a.seconds
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D0={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1063-second-two-invisible-pencils-offset1.json'))
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1039-capacity-atlas-quotients-offset1.json'))}
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def prim(v):
    D=math.lcm(*(int(sp.denom(x))for x in v));return tuple(int(x*D)for x in v)
def rrs(U):
    A=U.T.rref()[0]
    return tuple(tuple(r)for r in A.tolist()if any(r))
def check(E):
    H0=H[tuple(E['helpers']),tuple(E['profile'])];m=E['profile'];h=E['helpers'];I0=I+h;W=D0[tuple(h)];L=W['lines'];n=len(L)
    T0=[sp.Matrix([F[k][i]for i in I0])for k in 'uvw'];T0=[B[:,list(B.rref()[1])]for B in T0]
    L0=sp.Matrix(L);first=list(L0.T.rref()[1]);P0=L0[first,:].inv()
    def func(i):
        z=W['cuts'][i];d=dict(zip(z['J'],z['y']));b=sp.Matrix([d.get(j,0)for j in range(n)])
        return P0*b[first,:],b
    def original(f):
        return T0[0].T*sp.Matrix.diag(*(T0[1]*f))*T0[2]
    Q=sp.Matrix([L[j]for j in range(n)if m[j]]).nullspace()
    V0=[original(f)for f in Q]
    assert all(t.rank()==1 for t in V0)and len(V0)==1
    U=st(V0[0].columnspace(),V0[0].rows);V=st(V0[0].T.columnspace(),V0[0].cols)
    A=st(U.T.nullspace(),U.rows).T;B=st(V.T.nullspace(),V.rows).T
    # Compare visible physical spans to the recorded chart before using them.
    X,Y=[read(z)for z in H0['physical_uw_spaces']]
    assert U.row_join(X).rank()==U.cols==X.cols and V.row_join(Y).rank()==V.cols==Y.cols
    def projected(f,side):
        M=original(f)
        return A*M if side==0 else M*B.T if side==1 else A*M*B.T
    K=st(sp.Matrix([L[j]for j in range(n)if m[j]]).T.columnspace(),L0.cols)
    states=[(K,K)];use=[];records=[];t=sp.symbols('t')
    target=[tuple(read(U) for U in z['spaces'])for z in E['paired_leaves']]
    def covered(U,V):
        return any(A.row_join(U).rank()==A.cols and B.row_join(V).rank()==B.cols for A,B in target)
    for k,J in enumerate(E['pencils']):
        if time.monotonic()>deadline or all(covered(U,V)for U,V in states):break
        i,j=J['pair'];f,x=func(i);g,y=func(j)
        u,v=[g if r is None else sp.Matrix(prim(f+sp.Rational(r)*g))for r in J['roots']]
        New={}
        for U,V in states:
            for a,b in [(u,v),(v,u)]:
                X0=U*st((a.T*U).nullspace(),U.cols);Y0=V*st((b.T*V).nullspace(),V.cols)
                S=sp.Matrix.hstack(f,g).T
                if not X0.cols or not Y0.cols or not any(S*X0)or not any(S*Y0):continue
                if any(not any(D*X0)or not any(D*Y0)for D in records):continue
                New[(rrs(X0),rrs(Y0))]=(X0,Y0)
        Old={(rrs(X0),rrs(Y0))for X0,Y0 in states}
        if set(New)==Old:continue
        side=J['side'];a,b=J['minor'];cap=sum(c for c,x,y in zip(m,x,y)if x or y)+2
        assert cap==len(a)==len(b)
        F1,F2=projected(f,side)[a,b],projected(g,side)[a,b]
        P=sp.Poly(J['p'],t);Q0=sp.Poly(J['q'],t);Div=sp.Poly(J['d'],t)
        fac=sp.Poly(1,t)
        for mi,u0,v0 in zip(m,x,y):
            if mi and (u0 or v0):fac*=sp.Poly(u0+t*v0,t)**mi
        assert P==fac*Q0 and fac==Div and not P.is_zero and P.degree()<=cap
        W1=sp.Poly(1,t)
        for u0 in J['roots']:
            if u0 is not None:W1*=sp.Poly(t-sp.Rational(u0),t)
        assert Q0.degree()==W1.degree()and not Q0.div(W1)[1]
        for j0 in range(cap+1):assert (F1+j0*F2).det(method='bareiss')==P.eval(j0)
        states=list(New.values());records.append(S);use.append(k)
    ok=all(covered(U,V)for U,V in states)
    return dict(helpers=h,profile=m,visible_distribution=E['visible_distribution'],verified=ok,
                used_pencils=use,states=len(states),covered=sum(covered(U,V)for U,V in states))
out=[]
for E in C:
    if time.monotonic()>deadline:break
    z=check(E);out.append(z);print(z,flush=True)
with Path(f'FMM-A1067-independent-second-invisible-pencils-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),sum(x['verified']for x in out),flush=True)
