"""Recover literal anchors directly by exact spectral projectors on the known affine slices."""
import itertools,json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=next(z for z in json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))if z['subchart']==0)
Z=json.load(open('FMM-A1082-visible-scalar-feedback-useful-base.json'))
assert json.load(open('FMM-A1080-exact-independent-visible-scalar-replay.json'))['independent_scalar_equations']==4
Y=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]['constraints']
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==E['helpers'])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
h=E['helpers'];m=E['profile'];n=len(D['lines']);L=sp.Matrix(D['lines'])
V0=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[A[:,list(A.rref()[1])]for A in V0]
C=sp.Matrix.vstack(*[read(x['f'])for x in Y]);B=sp.Matrix([sp.Rational(x['gamma'])for x in Y])
P={j:read(z[1])for j,z in enumerate(E['external_bases'],start=n)}
P.update({j:L[j,:].T for j in range(n)if m[j]});P.pop(n)
u,w=[read(E['external_bases'][0][k])for k in (0,2)]
def phys(f):
    v=V*C.T*f;m0=U.T*sp.diag(*v)*W
    return m0-(B.T*f)[0]*u*w.T
rows=st([sp.Matrix(f)for f in sp.eye(C.rows).tolist()],C.rows)
Q=[x for M in Z['certificates']for x in read(M['panel']).tolist()]
Q=[list(r)for r in dict.fromkeys(map(tuple,Q))]
cap={j:m[j]if j<n else 1 for j in P}
states={};eligible=[]
for x in Q:
    f=sp.Matrix(x);g=phys(f);active=[j for j,T in P.items()if any(f.T*C*T)]
    states[tuple(x)]=(f,g,active)
for x,y in itertools.combinations(states,2):
    f,M,active0=states[x];g,N,active1=states[y]
    J=sorted(set(active0+active1));r=sum(cap[j]for j in J)
    if r>5 or not any(j in J for j in (12,14)):continue
    eligible.append((r,x,y,J))
eligible.sort()
out={};count=0
for r,x,y,J0 in eligible:
    count+=1
    f,M,_=states[x];g,N,_=states[y]
    for b in (0,1,-1,2,-2):
        X=M+b*N
        if X.rank()==r:break
    else:continue
    j=list(X.rref()[1]);i=list(X[:,j].T.rref()[1]);K=X[i,j];H=N[i,j]*K.inv()
    for c in (12,14):
        if c not in J0 or c in out:continue
        w0=((f+b*g).T*C*P[c])[0];assert w0
        l=(g.T*C*P[c])[0]/w0
        R=H-l*sp.eye(r);A=st(R.nullspace(),r)
        if A.cols!=1:continue
        Q0=A.row_join(st(R.columnspace(),r))
        if not Q0.det():continue
        D0=X[:,j]*K.inv()*A*Q0.inv()[0,:]*X[i,:]/w0
        slot={12:236,14:248}[c];k=(I+h).index(slot)
        v0=V[k,:].T;w1=next(j for j in range(L.cols)if L[c,j]);k0=v0[w1]/L[c,w1]
        assert v0==k0*L[c,:].T
        comparison=k0*U[k,:].T*W[k,:]
        if D0==comparison:
            out[c]=dict(slot=slot,f=write(f.T),g=write(g.T),t=b,minor=[i,j],cap=r,active=J0,native_slope=str(l),cohort_matrix=write(D0))
            print({k:v for k,v in out[c].items()if k!='cohort_matrix'},flush=True)
    if len(out)==2:break
rec=dict(helpers=h,profile=m,subchart=0,tested=count,eligible=len(eligible),weights_recovered=out)
with Path('FMM-A1103-scalar-plane-exact-spectral-anchors.json').open('x')as file:json.dump(rec,file,indent=2);file.write('\n')
print('TOTAL',count,len(out),flush=True)
