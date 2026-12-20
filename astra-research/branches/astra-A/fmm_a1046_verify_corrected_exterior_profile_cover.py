"""Combine independently checked branches, without treating any unknown as closed."""
import collections,itertools,json,math
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
I=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))['packet']
D={tuple(z['helpers']):z for z in json.load(open('FMM-A971-cocircuit-native-line-hybrids-e0-axis1-offset0.json'))}
C=json.load(open('FMM-A1015-visible-exterior-branches-offset0.json'))
H={(tuple(z['helpers']),tuple(z['profile'])):z for z in json.load(open('FMM-A1010-outside-visibility-and-pencils-offset0.json'))}
V={(tuple(z['helpers']),tuple(z['profile']))for z in json.load(open('FMM-A1014-independent-invisible-exterior-A1013.json'))if z['verified']}
def ident(z):return tuple(z['helpers']),tuple(z['profile']),tuple(z['visible_distribution'])
M={}
for f in Path('.').glob('FMM-A1026-independent-middle-spaces-*.json'):
 for z in json.load(open(f)):
    if z['verified']:M[ident(z)]=z['reason']
O={ident(z)for z in json.load(open('FMM-A1028-independent-split-axis-removals-first.json'))if z['verified']}
Q={ident(z)for z in json.load(open('FMM-A1029-independent-invisible-pencils-first.json'))if z['verified']}
P={(ident(z),z['subchart'])for z in json.load(open('FMM-A1037-independent-corrected-invisible-first.json'))if z['verified']and z['reason']!='verified-spaces'}
P|={(ident(z),z['subchart'])for z in json.load(open('FMM-A1044-independent-last-split-axis-corrected.json'))if z['verified']and z['reason']=='independent ranks'}
E2=json.load(open('FMM-A1035-corrected-two-invisible-subcharted.json'))
C2={ident(z):z for z in json.load(open('FMM-A1025-two-invisible-pencils-offset0.json'))}
A2={ident(z):z for z in C}
T2={}
for f in Path('.').glob('FMM-A1020-fast-joint-middle-direction-*.json'):
 for z in json.load(open(f)):
    if z.get('subchart')is None and (z['proof']or ident(z)not in T2):T2[ident(z)]=z
def read(M):return sp.Matrix(M).applyfunc(sp.Rational)
def st(V,r):
    return sp.Matrix.hstack(*V)if V else sp.zeros(r,0)
def same(U,V):return U.cols==V.cols==U.row_join(V).rank()
def meet(U,V):
    return U*st((st(V.T.nullspace(),V.rows).T*U).nullspace(),U.cols)
def check(H0,L0):
    h=H0['helpers'];m=H0['profile'];E=D[tuple(h)];J=I+h;L=E['lines'];n=len(L)
    X=[sp.Matrix([F[k][i]for i in J]) for k in 'uvw'];X=[B[:,list(B.rref()[1])]for B in X]
    B=sp.Matrix(L);p=list(B.T.rref()[1]);Inv=B[p,:].inv()
    def func(i):
        d=E['cuts'][i];w=sp.Matrix([dict(zip(d['J'],d['y'])).get(j,0)for j in range(len(L))])
        return Inv*w[p,:]
    def mat(f):return X[0].T*sp.Matrix.diag(*(X[1]*f))*X[2]
    Q0=[read(q)for q in H0['quotient_functionals']]
    K=sp.Matrix([L[j]for j,i in enumerate(m)if i]).nullspace()
    assert same(st(Q0,B.cols),st(K,B.cols))
    for k,J0 in H0['independent_outside_axes'].items():
        A=[mat(func(j))for j in J0];C=sp.Matrix.hstack(*[M if k=='0'else M.T for M in A])
        cap=sum(mi for j,mi in enumerate(m)if any((B*func(q))[j]for q in J0))+3
        assert C.rank()==cap
    assert '0'in H0['independent_outside_axes']
    R=[mat(f)for f in Q0]
    U,V=[read(z)for z in H0['physical_uw_spaces']]
    assert same(st(sp.Matrix.hstack(*R).columnspace(),R[0].rows),U)
    assert same(st(sp.Matrix.hstack(*(M.T for M in R)).columnspace(),R[0].cols),V)
    r=len(Q0)
    if r==2:
        assert H0['reason']=='matched-square-pencils' and all(v['multiplicity']==1 for v in H0['groups'])
        W0=st([read(v['quotient_weights'])for v in H0['groups']],2)
        assert W0.rank()==2 and U.cols==V.cols==2
        for j,Mx in enumerate(R):
            A=sum((sp.Rational(v['quotient_weights'][j])*read(v['U'])*read(v['W']).T for v in H0['groups']),sp.zeros(*R[0].shape))
            assert A==Mx
        need={(1,1),(1,2),(2,1)}
    else:
        assert r==1 and U.cols==V.cols==1
        need={(1,)}if len(H0['independent_outside_axes'])==2 else {(1,),(2,),(3,)}
    assert need=={tuple(z['visible_distribution'])for z in L0}
    out=[]
    for z in L0:
        k=ident(z);v=tuple(z['visible_distribution'])
        if k in O or k in M and M[k]!='verified-spaces':out.append(v);continue
        if k in Q:
            A0=A2[k];S0=[e for e in E2 if ident(e)==k]
            assert len(S0)==len(C2[k]['paired_leaves'])
            assert all((k,e['subchart'])in P for e in S0)
            assert M.get(k)=='verified-spaces'
            base=T2[k]['final'];out0=[]
            for g in C2[k]['paired_leaves']:
                Bases=[[[x for x in row]for row in base[str(n+i)][1]]for i in (0,1,2)]
                U0=[read(Bases[0]),meet(read(Bases[1]),read(g['spaces'][0])),meet(read(Bases[2]),read(g['spaces'][1]))]
                for t in S0:
                    if all(same(q,read(x[1]))for q,x in zip(U0,t['external_bases'])):
                        for i,j in enumerate(t['external_bases']):
                            assert same(read(j[0]),read(base[str(n+i)][0]))
                            assert same(read(j[2]),read(base[str(n+i)][2]))
                        for j,B0 in t['native_bases'].items():
                            assert same(read(B0[0]),read(base[j][0]))and same(read(B0[1]),read(base[j][2]))
                        out0.append(t['subchart']);break
            assert len(out0)==len(C2[k]["paired_leaves"])
            out.append(v);continue
        if z['exclusion']and z['exclusion']['reason']=='no-invisible-projected-rank':
            assert sum(v)==3
            PP=[f for f in Q0]
            PP.extend(func(j)for j in range(len(E['cuts'])))
            for f,g in itertools.combinations(Q0,2):
                for b in (-1,1):PP.append(f+b*g)
            K0=st(V.T.nullspace(),V.rows)
            panel=z['exclusion']['panel'];cap=sum(mi for j,mi in enumerate(m)if any((B*PP[q])[j]for q in panel))
            assert sp.Matrix.hstack(*[mat(PP[q])*K0 for q in panel]).rank()>cap
            out.append(v)
    print(h,m,'verified distributions',out,'total',len(need),flush=True)
    return dict(helpers=h,profile=m,verified=set(out)==need,visible_distributions=out)
G=collections.defaultdict(list)
for z in C:G[tuple(z['helpers']),tuple(z['profile'])].append(z)
out=[check(H[k],g)for k,g in G.items()]
assert all(z['verified']for z in out)
with Path('FMM-A1046-verified-exterior-profile-blocks.json').open('x')as file:
    json.dump(out,file,indent=2);file.write('\n')
print('TOTAL',len(out),flush=True)
