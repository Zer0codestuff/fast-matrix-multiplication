"""Independent direct rank checks for native-annihilator visibility obstructions."""
import argparse,collections,itertools,json,math
from pathlib import Path
import sympy as sp
p=argparse.ArgumentParser();p.add_argument('--tag',required=True)
p.add_argument('--visibility',default='FMM-A1010-outside-visibility-and-pencils-offset0.json')
p.add_argument('--proof',default='FMM-A1013-fast-invisible-exterior-offset0.json');a=p.parse_args()
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open(a.visibility))}
def basis(X):
    K=X.columnspace()
    return sp.Matrix.hstack(*K)if K else sp.zeros(X.rows,0)
def verify(E):
    H=C[tuple(E['helpers']),tuple(E['profile'])];G=D[tuple(E['helpers'])]
    m=H['profile'];out_n=18-sum(m);J=I+H['helpers'];ax=G['axis'];u,v=[k for k in range(3)if k!=ax]
    A=[sp.Matrix([F[k][i]for i in J]) for k in 'uvw'];A=[x[:,list(x.rref()[1])]for x in A]
    L=[tuple(x)for x in G['lines']];S={z:i for i,z in enumerate(L)};n=len(L)
    ids=[];multip=[]
    for w in A[ax].tolist():
        g=math.gcd(*w)*(1 if next(x for x in w if x)>0 else -1)
        ids.append(S[tuple(int(x)//g for x in w)]);multip.append(g)
    P0=sp.Matrix([L[j]for j in range(n)if m[j]]).nullspace()
    def physical(f):return A[u].T*sp.Matrix.diag(*(A[ax]*f))*A[v]
    M=[physical(f)for f in P0]
    V=[basis(sp.Matrix.hstack(*(X if k==0 else X.T for X in M)))for k in range(2)]
    N=[sp.Matrix(A0).applyfunc(sp.Rational)for A0 in H['physical_uw_spaces']]
    assert all(v.row_join(w).rank()==v.cols==w.cols for v,w in zip(V,N))
    def matrix(i):
        d=G['cuts'][i];R=dict(zip(d['J'],d['y']))
        return A[u].T*sp.Matrix.diag(*(multip[j]*R.get(k,0)for j,k in enumerate(ids)))*A[v]
    ranks={}
    def cap(panel):return sum(m[j]for j in set(itertools.chain(*[G['cuts'][i]['J']for i in panel])))
    for side,J in H['independent_outside_axes'].items():
        k=int(side);X=sp.Matrix.hstack(*[matrix(i)if k==0 else matrix(i).T for i in J])
        r=X.rank();assert r==cap(J)+out_n
        ranks[k]=r
    L0=[sp.Matrix.hstack(*X.T.nullspace()).T for X in V]
    P=E['proof'];remaining=E['remaining'];side=P['side']if 'side'in P else P['flattening']
    assert 18-sum(m)-E['visible']==remaining and V[side].cols==E['visible'] and side in ranks
    Z=[]
    def proj(i,j):
        M=matrix(i)
        if j==0:return L0[0]*M
        if j==1:return M*L0[1].T
        assert len(ranks)==2
        return L0[0]*M*L0[1].T
    if P['reason']=='projected-rank':
        j=P['removal'];J=P['panel']
        assert j in [1-k for k in ranks]or j==2 and len(ranks)==2
        X=sp.Matrix.hstack(*[proj(i,j)if side==0 else proj(i,j).T for i in J])
        assert X.rank()>cap(J)+remaining
    elif P['reason']=='rank-outside-visible-space':
        for q in P['records']:
            j=q['removal'];J=q['panel'];assert side==q['flattening']==1-j
            X=sp.Matrix.hstack(*[proj(i,j)if side==0 else proj(i,j).T for i in J])
            assert X.rank()==cap(J)+remaining
            Z.extend(X.T.nullspace())
        K=sp.Matrix.hstack(*Z).T.nullspace();X=sp.Matrix.hstack(*K)if K else sp.zeros(V[side].rows,0)
        r=X.row_join(V[side]).rank()-V[side].cols
        assert r==P['measured']<remaining
    else:raise RuntimeError(P)
    return dict(helpers=E['helpers'],profile=m,verified=True,visible=E['visible'],invisible_bound=remaining,
                projected_premises=len(ranks),reason=P['reason'])
out=[]
for E in json.load(open(a.proof)):
    if not E['proof']:continue
    V=verify(E);print(V,flush=True);out.append(V)
with Path(f'FMM-A1014-independent-invisible-exterior-{a.tag}.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)
