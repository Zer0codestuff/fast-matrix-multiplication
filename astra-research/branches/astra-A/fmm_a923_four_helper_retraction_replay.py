"""Reconstruct split retractions independently, and certify the last exact exceptional shift."""
import itertools,json
from pathlib import Path
import sympy as sp
F=json.load(open('FMM-A675-native-signed-aligned-full-313-exact.json'))
C=json.load(open('FMM-A849-universal-core-rank14-linear-substitution.json'))
P=C['packet']
old=json.load(open('FMM-A855-final-rational-exception-linear-death.json'))
def mat(x):return sp.Matrix(x).applyfunc(sp.Rational)
def vec(i,k):return mat(F['uvw'[k]][i])
bases=[sp.Matrix.hstack(*sp.Matrix.hstack(*[vec(i,k)for i in P]).columnspace())for k in range(3)]
pivot=[list(sp.Matrix([F[k][i]for i in P]).rref()[1])for k in 'uvw']
def setup(H,k):
    A=bases[k];d=A.cols
    B=sp.Matrix.hstack(A,*[vec(i,k)for i in H])
    B=sp.Matrix.hstack(*B.columnspace())
    assert B[:,:d]==A
    return d,B,[B.gauss_jordan_solve(vec(i,k))[0]for i in H]
def lin(A,b):
    if A.row_join(b).rank()!=A.rank():return None
    x=A.gauss_jordan_solve(b)[0]
    x=x.subs({v:0 for v in x.free_symbols})
    assert A*x==b
    return x
def retraction(d,Z,rows,targets):
    if not rows:return sp.eye(d).row_join(sp.zeros(d,Z[0].rows-d))
    A=sp.Matrix.hstack(*[Z[j][d:,:]for j in rows]).T
    Y=sp.Matrix.hstack(*[q-Z[j][:d,:]for j,q in zip(rows,targets)]).T
    L=lin(A,Y)
    return None if L is None else sp.eye(d).row_join(L.T)
def in_compact(x,k):return mat(x)[pivot[k],:]
def split_shift(CD,S):
    v=[None,None,None];ex=CD['proof']['exception']
    for k,x in zip(CD['constant_axes'],CD['contact']):v[k]=in_compact(x,k)
    v[ex['shift_axis']]=mat(ex['compact_shift']);return v
U0=in_compact(old['contact'][0],0);V0=in_compact(old['contact'][1],1);W0=mat(old['exception']['compact_shift'])
def same_exception(v):
    rr=[]
    for A,B in zip(v,[U0,V0,W0]):
        j=next(j for j,x in enumerate(B)if x)
        t=A[j]/B[j]
        assert A==t*B
        rr.append(t)
    assert sp.prod(rr)==1
    return rr
out=[]
for ix in range(4):
    R=json.load(open(f'FMM-A922-four-helper-fixed-contacts-packet{ix}.json'))
    H=R['helpers'];N=[setup(H,k)for k in range(3)]
    good=[]
    for q in R['candidates']:
        if not q['proof']:continue
        exc=q['proof']['exception']
        rel=mat(q['helper_relation']);J=[j for j,x in enumerate(rel)if x]
        K=[H.index(i)for i in q['C_kill']]
        cert=None
        for b in q['constant_axes']:
            B0,B,Y=N[b];M=sp.Matrix.hstack(*Y)
            if M[B0:,:].rank()!=3 or M[B0:,:]*rel!=sp.zeros(3,1):continue
            if M*rel!=B.gauss_jordan_solve(mat(q['contact'][q['constant_axes'].index(b)]))[0]:continue
            ax=next(k for k in q['constant_axes']if k!=b);cx=3-ax-b
            dx,A,U=N[ax];dC,C2,W=N[cx]
            o=A.gauss_jordan_solve(mat(q['contact'][q['constant_axes'].index(ax)]))[0]
            assert not any(o[dx:]);o=o[:dx,:]
            pc=retraction(dC,W,K,[sp.zeros(dC,1)]*len(K))
            if pc is None:continue
            for z in itertools.product([1,-1,2,-2,sp.Rational(1,2),sp.Rational(-1,2)],repeat=len(J)-1):
                scales=dict(zip(J,(1,*z)))
                rows=list(set(J)|set(j for j in range(len(H))if j not in K))
                targets=[scales.get(j,0)*o for j in rows]
                pa=retraction(dx,U,rows,targets)
                if pa is None:continue
                V=sp.Matrix.hstack(*[W[j][dC:,:]for j in K]).T
                y=sp.Matrix([rel[j]/scales[j]if j in scales else 0 for j in K])
                l=lin(V,y)
                if l is None:continue
                ell=sp.zeros(1,dC).row_join(l.T)
                assert all(not any(pa*U[j]) for j in range(len(H))if j not in K)
                assert all(not any(pc*W[j]) for j in K)
                assert all(pa*U[j]==scales[j]*o for j in J)
                assert all(not (ell*W[j])[0] for j in K if j not in J)
                assert all((ell*W[j])[0]*scales.get(j,0)==rel[j]for j in K)
                cert=dict(b=b,a=ax,c=cx,q=3,scales=scales,pa=pa.tolist(),pc=pc.tolist(),ell=ell.tolist(),
                          compact_support=[x[1].cols for x in N],
                          exception_scalar_identity=(same_exception(split_shift(q,H))if exc else None))
                break
            if cert:break
        assert cert is not None
        good.append(cert)
    assert good,ix
    print(ix,H,'exact independent retractions',len(good),
          'A855 exceptional shifts',sum(bool(x['exception_scalar_identity'])for x in good),flush=True)
    out.append(dict(packet=ix,helpers=H,certificates=good))
with Path('FMM-A923-four-helper-retraction-replay.json').open('x')as file:
    json.dump(out,file,indent=2,default=str);file.write('\n')
