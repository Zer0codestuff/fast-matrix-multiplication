"""Extract and deduplicate fixed coefficient 3-planes with uniquely forced low-deficit rows."""
import itertools,collections,json
from pathlib import Path
import sympy as sp
from flint import fmpq_mat
A=json.load(open('FMM-A1177-common-coefficient-cut-intersections.json'))
F=json.load(open('FMM-A1212-four-exterior-one-quotient-three-row-plane-atlas.json'))
G=json.load(open('FMM-A1184-three-external-finite-coefficient-plane-atlas.json'))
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
def contains(X,Y):return rank(join(X,Y))==rank(X)
W=list(map(rq,A['cut_rows']))
c=rq(A['triples'][0][-1]);J=row(meet(W[9],W[10]))
names=(8,9,10)
forced={};nonforced={};immediate=[]
def signature(I,R):
    return tuple((i,tuple(tuple(r)for r in w(row(Y)))) for i,Y in zip(I,R))
F=[]
for h in json.load(open('FMM-A1216-refined-four-exterior-parametric-line-extensions.json')):
    if h['dimension']!=1:continue
    V=row(rq(h['F']).col_join(rq(h['extension'])))
    assert V.rows==3
    F.append(dict(kind='fixed',key=h['key'],plane=w(V)))
for X in F:
    if X['kind']!='fixed':continue
    ff,prof,B=X['key']
    p=list(prof)+[1]*len(B)
    if sorted(z for z in p if z)!=[1,1,1,1,1] and sorted(z for z in p if z)!=[1,1,1,2]:continue
    pairs=sorted([(j,r)for j,r in zip(names,prof)if r]+[(j,1)for j in B])
    I,b=map(list,zip(*pairs))
    U=rq(X['plane'])
    P=[row(meet(U,W[j]))for j in I]
    assert all(S.rows>=r for S,r in zip(P,b))
    key=signature(I,P)
    if any(S.rows>r for S,r in zip(P,b)):
        nonforced[(key,tuple(b))]=dict(I=I,b=b,rows=[w(P0)for P0 in P],plane=w(U))
        continue
    L=dict(zip(I,P))
    if all(i in L and contains(L[i],c)for i in [9,10,11]):
        immediate.append([I,'triple-c']);continue
    closed=False
    for i,j in [(9,10),(10,9)]:
        if i in L and j in L and 11 in L and contains(L[i],J):
            Z=meet(L[j],J)
            if Z.rows and any(not contains(c,Z[t,:])for t in range(Z.rows)):
                immediate.append([I,'parametric A1187']);closed=True;break
    if closed:continue
    for a0 in G['finite'][1:]:
        if all(j in L and contains(L[j],rq(X))for j,X in zip(a0['cuts'],a0['rows'])):
            immediate.append([I,'finite A1188']);closed=True;break
    if closed:continue
    forced[key]=dict(I=I,b=b,rows=[w(P0)for P0 in P],plane=w(U))
print('forced',len(forced),'nonforced',len(nonforced),'immediate',len(immediate),flush=True)
for j,r in enumerate(forced.values()):print(j,r['I'],r['b'],flush=True)
with Path('FMM-A1218-four-exterior-more-fixed-low-deficit-rows.json').open('x')as file:
    json.dump(dict(forced=list(forced.values()),nonforced=list(nonforced.values()),immediate=immediate),file,separators=(',',':'));file.write('\n')
