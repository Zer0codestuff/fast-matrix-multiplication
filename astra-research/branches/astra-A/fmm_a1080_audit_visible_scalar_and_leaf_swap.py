"""Independently replay visible scalars with exact determinant interpolation."""
import json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
E=json.load(open('FMM-A1069-second-two-invisible-subcharts.json'))
A=next(z for z in E if z['subchart']==0);B=next(z for z in E if z['subchart']==1)
Z=json.load(open('FMM-A1074-exact-visible-scalar-removal-base.json'))[0]
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==A['helpers'])
def parse(s):return sp.Matrix(s).applyfunc(sp.Rational)
def same(U,V):return U.cols==V.cols==U.row_join(V).rank()
assert A['profile']==B['profile'] and A['native_bases']==B['native_bases'] and A['external_modes']==B['external_modes']
for i,j in [(0,0),(1,2),(2,1)]:
    assert all(same(parse(M),parse(N))for M,N in zip(A['external_bases'][i],B['external_bases'][j]))
R=[sp.Matrix([F[k][i]for i in I+A['helpers']])for k in 'uvw'];U,V,W=[r[:,list(r.rref()[1])]for r in R]
L=sp.Matrix(D['lines']);m=A['profile'];n=L.rows
fac={j:[parse(G[0]),L[j,:].T,parse(G[1])]for j in range(n)if m[j]for G in [A['native_bases'][str(j)]]}
for i,g in enumerate(A['external_bases']):fac[n+i]=list(map(parse,g))
u=fac[n][0];w=fac[n][2];a=[]
for T in Z['constraints']:
    f=parse(T['f']);g=sp.Rational(T['gamma']);Q=V*f.T
    M=sum((Q[i,0]*U[i,:].T*W[i,:]for i in range(len(I+A['helpers']))),sp.zeros(U.cols,W.cols))
    live=[j for j,R in fac.items()if any(f*R[1])]
    cap=sum(m[j]if j<n else 1 for j in live)
    if T['kind']=='quotient':
        assert live==[n] and M==g*u*w.T and g
    else:
        assert cap==T['cap'];i,j=T['minor'];P=M[i,j];Q=(u*w.T)[i,j]
        det=P.det(method='bareiss')
        assert det and len(i)==len(j)==cap
        v=(P-Q).det(method='bareiss')
        assert det-v!=0 and (P-g*Q).det(method='bareiss')==0 and det/(det-v)==g
    a.append(f)
    print(T['kind'],list(f),g,cap,flush=True)
AA=sp.Matrix.vstack(*a);assert AA.rank()==4
out=dict(profile=m,helpers=A['helpers'],source='FMM-A1074-exact-visible-scalar-removal-base.json',
         independent_scalar_equations=4,free_middle_dimension=V.cols-AA.rank(),leaf0_leaf1_equal_after_invisible_swap=True)
with Path('FMM-A1080-exact-independent-visible-scalar-replay.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print(out,flush=True)
