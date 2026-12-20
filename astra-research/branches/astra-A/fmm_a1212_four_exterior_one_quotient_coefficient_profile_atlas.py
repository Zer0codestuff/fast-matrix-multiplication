"""Reduce 3D coefficient planes paying five cut deficits using fixed singleton lines."""
import itertools,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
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
single=(0,1,2,3,4,5,6,7,11);var=(8,9,10)
cases=[];c=row(W[11])
for prof in itertools.product(range(4),repeat=3):
    nv=sum(prof)
    if nv>5 or nv==0:continue
    for fixed in itertools.combinations(single,5-nv):
        if not fixed:continue # no-fixed cases only in (3,2),(3,1,1) and (2,2,1)
        F=row(join(*(W[i]for i in fixed)))
        r=F.rows
        if r>3:continue
        L=ker(F)
        R=[row(W[i]*L)for i in var]
        t=[prof[j]-(W[i].rows-Q.rows)for j,(i,Q)in enumerate(zip(var,R))]
        if any(x>3-r for x in t):continue
        g=(r,tuple(prof),fixed)
        if r==3:
            cases.append(dict(key=g,kind='fixed',plane=w(F),t=t));continue
        if r==2:
            J=sp.eye(L.cols)
            for i,k in enumerate(t):
                if k>0:J=row(meet(J,R[i]))
            if not J.rows:continue
            if J.rows==1:
                Q=row(F.col_join(lift(J,L)))
                cases.append(dict(key=g,kind='fixed',plane=w(Q),t=t));continue
            cases.append(dict(key=g,kind='line-in',F=w(F),extension=w(lift(J,L)),t=t))
            continue
        assert r==1
        # The only genuine new single-fixed pattern here is (2,1,1).
        if max(prof)>2 or sorted(prof)!=[1,1,2]:
            cases.append(dict(key=g,kind='prehandled-high',t=t));continue
        if fixed==(11,):
            # A double cut 9/10 has to pay c unless it has all three dimensions
            # (then the already excluded [3,1,1] can be chosen). The single at the
            # other high cut must therefore be paid away from c.
            for j,i in enumerate(var):
                if i in (9,10) and prof[j]==1:t[j]=1
        if 2 in t:
            i=t.index(2)
            X=R[i];H=[row(meet(X,R[j]))for j,k in enumerate(t)if k==1]
            if any(not a.rows for a in H):continue
            if len(H)==2 and all(a.rows==1 for a in H) and rank(join(*H))==2:
                Q=row(F.col_join(lift(join(*H),L)))
                cases.append(dict(key=g,kind='fixed',plane=w(Q),t=t));continue
            cases.append(dict(key=g,kind='plane-in',F=w(F),envelope=w(lift(X,L)),meet=[w(lift(Y,L))for Y in H],t=t))
        else:
            cases.append(dict(key=g,kind='plane-meets',F=w(F),meet=[w(lift(R[i],L))for i,k in enumerate(t)if k==1],t=t))
from collections import Counter
cnt=Counter(t['kind']for t in cases)
print('coefficient W3 residual shape',dict(cnt),flush=True)
for C in cases:
    if C['kind']!='fixed':
        print(C['kind'],C['key'],C.get('t'),[len(k)for k in C.get('meet',[])],len(C.get('extension',[])),flush=True)
with Path('FMM-A1212-four-exterior-one-quotient-three-row-plane-atlas.json').open('x')as file:
    json.dump(cases,file,separators=(',',':'));file.write('\n')
