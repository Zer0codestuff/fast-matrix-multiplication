"""Rebuild all actual visible possibilities and initial confinement for packet two."""
import itertools,json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
C=json.load(open('FMM-A1101-visible-exterior-branches-offset2.json'))
h=C[0]['helpers'];raw=I+h
D=next(x for x in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))if x['helpers']==h)
H={tuple(z['profile']):z for z in json.load(open('FMM-A1039-capacity-atlas-quotients-offset2.json'))}
def st(M,n):return sp.Matrix.hstack(*M)if M else sp.zeros(n,0)
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def eq(U,V):return U.cols==V.cols==U.row_join(V).rank()
def meet(U,V):
    A=st(V.T.nullspace(),V.rows).T*U
    return U*st(A.nullspace(),A.cols)
A=[sp.Matrix([F[k][i]for i in raw])for k in 'uvw']
U,V,W=[B[:,list(B.rref()[1])]for B in A];d=V.cols
L=sp.Matrix(D['lines']);n=L.rows;seed=list(L.T.rref()[1]);S=L[seed,:].inv()
def physical(f):
    b=V*f
    return sum((b[i,0]*U[i,:].T*W[i,:]for i in range(len(raw))),sp.zeros(U.cols,W.cols))
def pair_data(m):
    r0=H[tuple(m)];P=st([read(T)for T in r0['quotient_functionals']],d)
    K=st(sp.Matrix([L[j,:].tolist()[0]for j,m0 in enumerate(m)if m0]).T.columnspace(),d)
    assert eq(P,st(K.T.nullspace(),d)) and P.cols in (1,2)
    f=[];ys=[]
    for a0 in D['cuts']:
        t=dict(zip(a0['J'],a0['y']));y=sp.Matrix([t.get(i,0)for i in range(n)])
        a=S*y[seed,:];assert L*a==y
        f.append(a);ys.append(y)
    e=18-sum(m);ranks={}
    for s,J in r0['independent_outside_axes'].items():
        k=int(s);cuts=[physical(f[i])for i in J]
        A=sp.Matrix.hstack(*[B if k==0 else B.T for B in cuts]);r=A.rank()
        assert r==sum(m[j]for j in range(n)if any(ys[i][j]for i in J))+e
        ranks[s]=r
    assert '0' in ranks
    Z=[physical(v)for v in P.columnspace()]
    m0=[st(sp.Matrix.hstack(*[M if k==0 else M.T for M in Z]).columnspace(),(U,W)[k].cols)for k in range(2)]
    assert all(eq(x,read(y))for x,y in zip(m0,r0['physical_uw_spaces']))
    assert m0[0].cols==m0[1].cols==r0['modals'][0]==r0['modals'][1]
    if P.cols==1:
        G=[(m0[0],m0[1],sp.ones(1,1))]
    else:
        G=[(read(z['U']),read(z['W']),sp.Matrix(z['quotient_weights']).applyfunc(sp.Rational))for z in r0['groups']]
        assert len(G)>=2 and all(u.cols==w.cols and u.rank()==u.cols and w.rank()==w.cols for u,w,q in G)
        # With independent left factors, every visible middle/right pair
        # lies in the exact quotient rowspace. Two independent factors on
        # *both* opposed coordinates give exactly these two Segre lines.
        assert all(st([g[k]for g in G],G[0][k].rows).rank()==m0[k].cols for k in (0,1))
        assert all(q.row_join(q2).rank()==2 for (_,_,q),(_,_,q2) in itertools.combinations(G,2))
        for i,T in enumerate(Z):
            assert sum((q[i]*u*w.T for u,w,q in G),sp.zeros(T.rows,T.cols))==T
    f=P.columnspace()+f+[P[:,i]+a*P[:,j] for i,j in itertools.combinations(range(P.cols),2)for a in (-1,1)]
    Z=[physical(a)for a in f]
    degree={(r0['forced_visible_count']):None}
    expected=[k for k in itertools.product(*(range(u.cols,4)for u,w,q in G))if sum(k)<=3 and (not len(ranks)==2 or sum(k)==m0[0].cols)]
    return P,K,G,m0,expected,f,Z,ranks
out=[]
for m in sorted(set(tuple(z['profile'])for z in C)):
    P,K,G,m0,expected,f,Z,ranks=pair_data(m)
    charts=[x for x in C if tuple(x['profile'])==m]
    assert set(expected)==set(tuple(z['visible_distribution'])for z in charts)
    for z in charts:
        v=z['visible_distribution'];R=[];mode=[]
        for c,(u,w,q) in zip(v,G):
            a=P.T.gauss_jordan_solve(q)[0];a=a.subs({v:0 for v in a.free_symbols})
            for i in range(c):
                R.append([u if c==u.cols else sp.eye(U.cols),K.row_join(a),w]);mode.append('visible')
        for _ in range(3-sum(v)):R.append([sp.eye(U.cols),K,sp.eye(W.cols)]);mode.append('invisible')
        assert mode==z['external_modes']
        N={j:[sp.eye(U.cols),sp.eye(W.cols)]for j in range(n)if m[j]}
        S0=z['exclusion']
        assert not S0 or S0['reason']=='no-invisible-projected-rank'
        for ids,k in z['tight']:
            J=[j for j in N if any((L[j,:]*f[i])[0]for i in ids)]
            E=[j for j,T in enumerate(R)if any(any(f[i].T*T[1])for i in ids)]
            B=sp.Matrix.hstack(*[Z[i]if k==0 else Z[i].T for i in ids]);cap=sum(m[j]for j in J)+len(E)
            assert cap==B.rank()
            Q=st(B.columnspace(),B.rows)
            for j in J:N[j][k]=meet(N[j][k],Q)
            for j in E:R[j][2*k]=meet(R[j][2*k],Q)
        assert all(eq(u,v)for X,Y in zip(R,z['external_bases'])for u,v in zip(X,map(read,Y)))
        assert all(eq(u,v)for j,X in N.items()for u,v in zip(X,map(read,z['native_bases'][str(j)])))
        O=dict(profile=m,visible_distribution=v,verified=True,space_saturations=len(z['tight']),outside_independence=ranks)
        out.append(O);print(O,flush=True)
assert len(out)==11
with Path('FMM-A1108-independent-third-visible-cover.json').open('x')as file:json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)
