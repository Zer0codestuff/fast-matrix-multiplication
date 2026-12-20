"""Audit each learned four-dyad scalar using exact minors and separately assembled slices."""
import json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
Z=json.load(open('FMM-A1085-four-fixed-dyads-base.json'))[0]
E=next(z for z in json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))if z['subchart']==0)
Y=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]['constraints']
P=json.load(open('FMM-A1078-visible-scalar-feedback-base.json'))
assert json.load(open('FMM-A1086-independent-scalar-feedback.json'))['verified']
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==E['helpers'])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in q]for q in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
L=sp.Matrix(D['lines']);n=L.rows;h=E['helpers'];m=E['profile']
U,V,W=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[B[:,list(B.rref()[1])]for B in (U,V,W)];d=V.cols
G={int(j):list(map(read,M))for j,M in P['final'].items()}
G[n]=list(map(read,E['external_bases'][0]));C={int(j):q for j,q in Z['constraints'].items()}
eq={j:[] for j in C};val={j:[] for j in C};sequence=[]
for j,R in C.items():
    for q in R:
        if 'seq' in q:
            sequence.append((q['seq'],j,q));continue
        f=read(q['f']);g=sp.Rational(q['gamma'])
        if j==n:assert q in Y
        else:assert not any(f*G[j][1]) and not g
        eq[j].append(f);val[j].append(g)
def alpha(j,f):
    B=sp.Matrix.vstack(*eq[j])
    T=st(B.nullspace(),d)
    if any(f*T):return None
    return (B.T.gauss_jordan_solve(f.T)[0].T*sp.Matrix(val[j]))[0]
def check(f,z):
    active=[j for j,T in G.items()if any(f*T[1]) and (j not in C or alpha(j,f)!=0)]
    cap=sum(m[j]if j<n else 1 for j in active)
    assert cap==z['cap'] and active==z['active']
    R0=V*f.T
    M=sum((R0[i,0]*U[i,:].T*W[i,:]for i in range(len(I+h))),sp.zeros(U.cols,W.cols))
    i,j=z['minor'];B=M[i,j];assert len(i)==len(j)==cap and B.det(method='bareiss')
    fixed=[j for j in C if j in active];U1=st([G[j][0]for j in fixed],U.cols);W1=st([G[j][2]for j in fixed],W.cols)
    assert M.row_join(U1).rank()==M.col_join(W1.T).rank()==cap
    assert U1.rank()==W1.rank()==len(fixed)
    R=W1[j,:].T*B.inv()*U1[i,:];assert not any(R[k,l]for k in range(len(fixed))for l in range(len(fixed))if k!=l)
    return fixed,{j:1/R[k,k]for k,j in enumerate(fixed)}
events=[]
for a,j,q in sorted(sequence):
    f=read(q['f']);g=sp.Rational(q['gamma'])
    F0,V0=check(f,q);assert V0[j]==g and alpha(j,f)is None
    eq[j].append(f);val[j].append(g);events.append(dict(group=j,scalar=str(g),cap=q['cap'],fixed_active=F0))
    print(events[-1],flush=True)
B={}
for j,R in C.items():
    X=sp.Matrix.vstack(*eq[j]);y=X.gauss_jordan_solve(sp.Matrix(val[j]))[0]
    y=y.subs({v:0 for v in y.free_symbols});B[j]=dict(offset=write(y),kernel=write(st(X.nullspace(),d)),free=d-X.rank())
out=dict(helpers=h,profile=m,subchart=0,all_verified=True,new_events=events,fixed=B)
with Path('FMM-A1087-independent-four-dyad-affines.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print({j:b['free']for j,b in B.items()},flush=True)
