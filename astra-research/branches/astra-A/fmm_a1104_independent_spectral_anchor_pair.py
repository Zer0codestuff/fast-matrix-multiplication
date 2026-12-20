"""Both A1090 anchors from one pencil: certify via exact eigenblocks and full physical slices."""
import json,itertools
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
T=json.load(open('FMM-A1103-scalar-plane-exact-spectral-anchors.json'))
E=next(z for z in json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))if z['subchart']==0)
Y=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]['constraints']
assert json.load(open('FMM-A1080-exact-independent-visible-scalar-replay.json'))['independent_scalar_equations']==4
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==E['helpers'])
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def write(M):return [[str(x)for x in r]for r in M.tolist()]
h=E['helpers'];m=E['profile'];n=len(D['lines']);L=sp.Matrix(D['lines'])
V0=[sp.Matrix([F[k][i]for i in I+h])for k in 'uvw'];U,V,W=[A[:,list(A.rref()[1])]for A in V0]
C=sp.Matrix.vstack(*[read(x['f'])for x in Y]);B=sp.Matrix([sp.Rational(x['gamma'])for x in Y])
P={j:read(z[1])for j,z in enumerate(E['external_bases'],start=n)}
P.update({j:L[j,:].T for j in range(n)if m[j]});P.pop(n)
u,w=[read(E['external_bases'][0][k])for k in (0,2)]
def phys(f):
    v=V*C.T*f;m0=-(B.T*f)[0]*u*w.T
    for i in range(len(I+h)):m0+=v[i]*U[i,:].T*W[i,:]
    return m0
groups=T['weights_recovered'];assert set(groups)=={'12','14'}
A,B0=groups['12'],groups['14']
assert all(A[k]==B0[k]for k in ('f','g','t','minor','cap','active'))
f,g=read(A['f']).T,read(A['g']).T;t=A['t'];q=f+t*g
X,N=phys(q),phys(g)
i,j=A['minor'];K=X[i,j]
active=sorted(a for a,P0 in P.items()if any(sp.Matrix.vstack(f.T,g.T)*C*P0))
assert active==A['active']==[12,14,17] and sum(m[a]if a<n else 1 for a in active)==K.rows==K.cols==3
assert K.det(method='bareiss') and X.rank()==3
R=N[i,j]*K.inv();x=sp.symbols('s');poly=R.charpoly(x).as_poly()
roots=sp.roots(poly.as_expr(),x);assert len(roots)==3 and all(k==1 for k in roots.values())
cert=[]
for k,Z in groups.items():
    k=int(k);b=(q.T*C*L[k,:].T)[0]
    l=(g.T*C*L[k,:].T)[0]/b;assert roots[l]==1 and l==sp.Rational(Z['native_slope'])
    # Use the polynomial projector, not the kernel-image basis algorithm.
    J=sp.eye(3)
    for a in roots:
        if a!=l:J=J*(R-a*sp.eye(3))/(l-a)
    assert J.rank()==1 and J*J==J and R*J==l*J
    X0=X[:,j]*K.inv()*J*X[i,:]/b
    assert X0==read(Z['cohort_matrix'])
    slot=Z['slot'];s=(I+h).index(slot)
    j0=next(j for j in range(L.cols)if L[k,j]);a=V[s,j0]/L[k,j0]
    assert V[s,:]==a*L[k,:] and X0==a*U[s,:].T*W[s,:]
    cert.append(dict(slot=slot,native_group=k,slope=str(l),physical_weight=str(a),verified=True))
out=dict(helpers=h,profile=m,subchart=0,characteristic_polynomial=str(poly.as_expr()),cohorts=cert)
with Path('FMM-A1104-independent-single-pencil-native-anchors.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
