"""Refine line-in families: at least two of the paid rows must leave F."""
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
def lift(M,T):
    if not M.rows:return sp.zeros(0,T.rows)
    K,V=T.T.gauss_jordan_solve(M.T);return K.subs({v:0 for v in V}).T
W=list(map(rq,A['cut_rows']))
c=row(W[11]);J=row(meet(W[9],W[10]))
names=(8,9,10)
U0=[]
for X in F:
    if X['kind']!='line-in':continue
    ff,prof,B=X['key']
    p=list(prof)+[1]*len(B)
    if sorted(z for z in p if z)!=[1,1,1,1,1] and sorted(z for z in p if z)!=[1,1,1,2]:continue
    R=rq(X['F']);assert R.rows==2 and row(R)!=J
    if sum(bool(a)for a in prof)<2:continue
    K=ker(R);New=rq(X['extension']);P=[row(W[i]*K)for i in names]
    for v in itertools.product((0,1),repeat=3):
        if sum(v)<2 or any(a>b for a,b in zip(v,prof)):continue
        if any(b-a>meet(R,W[i]).rows for a,b,i in zip(v,prof,names)):continue
        J0=row(New*K)
        for i,k in enumerate(v):
            if k:J0=row(meet(J0,P[i]))
        if not J0.rows:continue
        D=row(lift(J0,K))
        U0.append(dict(key=X['key'],paid_leave_F=v,F=w(R),extension=w(D),dimension=D.rows))
for X in U0:print(X['key'],'leave',X['paid_leave_F'],'dim',X['dimension'],flush=True)
print('refined',collections.Counter(x['dimension']for x in U0),flush=True)
with Path('FMM-A1216-refined-four-exterior-parametric-line-extensions.json').open('x')as file:
    json.dump(U0,file,separators=(',',':'));file.write('\n')
