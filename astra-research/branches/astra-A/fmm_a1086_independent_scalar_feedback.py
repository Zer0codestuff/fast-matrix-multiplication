"""Recompute the nine effective saturation panels using independent Kronecker assembly."""
import json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1082-visible-scalar-feedback-useful-base.json'))
E=next(z for z in json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))if z['subchart']==0)
Y=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]['constraints']
A0=json.load(open('FMM-A1080-exact-independent-visible-scalar-replay.json'))
assert A0['independent_scalar_equations']==4 and A0['profile']==E['profile']
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==E['helpers'])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def meet(U,V):
    A=st(V.T.nullspace(),V.rows).T*U
    return U*st(A.nullspace(),U.cols)
def eq(U,V):return U.cols==V.cols==U.row_join(V).rank()
L=sp.Matrix(D['lines']);n=L.rows;h=E['helpers'];m=E['profile']
U,V,W=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[A[:,list(A.rref()[1])]for A in (U,V,W)]
R=sp.Matrix.vstack(*[read(x['f'])for x in Y]);B=sp.Matrix([sp.Rational(x['gamma'])for x in Y])
G={j:[read(c[0]),L[j,:].T,read(c[1])]for j in range(n)if m[j]for c in [E['native_bases'][str(j)]]}
for j,M in enumerate(E['external_bases']):G[n+j]=list(map(read,M))
u,_,w=G.pop(n);cap={j:m[j]if j<n else 1 for j in G}
assert all(eq(x,y)for j,c in G.items()for x,y in zip(c,map(read,Z['initial'][str(j)])))
def flatten(P,side):
    kd=P*R;v=V*kd.T;c=(P*B).T
    A,B0,aa,bb=(U,W,u,w) if side==0 else (W,U,w,u)
    M=-aa*sp.kronecker_product(c,bb.T)
    for i in range(A.rows):M+=A[i,:].T*sp.kronecker_product(v[i,:],B0[i,:])
    return M,kd
proof=[]
for j in Z['useful']:
    J=Z['certificates'][j];P=read(J['panel']);s=J['side'];a,b=s,2-s
    M,kd=flatten(P,s);n0=M.rank()
    active=[j for j,T in G.items()if any(kd*T[1])]
    assert n0==sum(cap[j]for j in active)==J['cap'] and J['active']==active
    R0=st(M.columnspace(),M.rows);N=st(M.nullspace(),M.cols).T
    for i in active:
        G[i][a]=meet(G[i][a],R0)
        if G[i][1].cols==1:
            Q=N*sp.kronecker_product(kd*G[i][1],sp.eye(M.cols//P.rows))
            G[i][b]=meet(G[i][b],st(Q.nullspace(),Q.cols))
        elif G[i][b].cols==1:
            Q=N*sp.kronecker_product(kd,G[i][b])
            G[i][1]=meet(G[i][1],st(Q.nullspace(),Q.cols))
        assert all(g.cols>=cap[i]for g in G[i])
    proof.append(dict(panel_id=j,rank=n0,active=active))
for fn in ['FMM-A1082-visible-scalar-feedback-useful-base.json','FMM-A1078-visible-scalar-feedback-base.json']:
    other=json.load(open(fn))['final']
    assert all(eq(x,y)for j,c in G.items()for x,y in zip(c,map(read,other[str(j)])))
out=dict(helpers=h,profile=m,subchart=0,replayed=proof,verified=True,remaining_dims={str(j):[Q.cols for Q in c]for j,c in G.items()})
with Path('FMM-A1086-independent-scalar-feedback.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
