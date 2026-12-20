"""Parametric 3D planes: identify fixed 2D subplanes charged at three cuts."""
import itertools,collections,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1212-four-exterior-one-quotient-three-row-plane-atlas.json'))
def rq(X): return sp.Matrix(X).applyfunc(sp.Rational)
def w(X):return [[str(v)for v in t]for t in X.tolist()]
def ker(X):
    V=X.nullspace()
    return sp.Matrix.hstack(*V)if V else sp.zeros(X.cols,0)
def rank(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def row(M):
    R=M.rref()[0]
    return R[:rank(R),:]
def join(*Xs):return sp.Matrix.vstack(*Xs)
def meet(X,Y):return ker(join(ker(X).T,ker(Y).T)).T
W=list(map(rq,A['cut_rows']))
V=[];names=(8,9,10)
for X in F:
    if X['kind'] not in ('plane-in','plane-meets'):continue
    _,b,ff=X['key'];assert len(ff)==1
    f=ff[0]
    if X['kind']=='plane-meets':
        assert f==11
        K=ker(W[f])
        R=[row(W[i]*K)for i in names]
        assert not meet(R[0],join(R[1],R[2])).rows
        assert meet(R[1],R[2]).rows==1
        print('parametric A1187 closes',X['key'],flush=True)
        continue
    K=ker(W[f]);R=[row(W[i]*K)for i in names]
    i=b.index(2);J=[j for j in range(3)if j!=i]
    H=[row(meet(R[i],R[j]))for j in J]
    if i==0:
        assert all(h.rows==1 for h in H)and H[0]==H[1]
        print('four in fixed subplane closes',X['key'],flush=True)
        continue
    assert H[0].rows==1 and H[1].rows==2
    if meet(*H).rows:
        Y=K.T.gauss_jordan_solve(H[1].T)[0]
        Y=Y.subs({r:0 for r in Y.free_symbols})
        U=row(W[f].col_join(Y.T))
        print("exceptional fixed plane",X["key"],w(U),flush=True)

    Y=K.T.gauss_jordan_solve(H[0].T)[0]
    Y=Y.subs({r:0 for r in Y.free_symbols})
    U=row(W[f].col_join(Y.T))
    Q=[meet(U,W[j])for j in (f,8,names[i])]
    assert all(R0.rows==1 for R0 in Q)
    V.append(dict(key=X['key'],I=[f,8,names[i]],b=[1,1,1],rows=[w(R0)for R0 in Q],plane=w(U)))
    print('fixed projection',X['key'],[f,8,names[i]],flush=True)
with Path('FMM-A1219-five-three-charge-fixed-projections-all.json').open('x')as file:
    json.dump(dict(forced=V),file,separators=(',',':'));file.write('\n')
