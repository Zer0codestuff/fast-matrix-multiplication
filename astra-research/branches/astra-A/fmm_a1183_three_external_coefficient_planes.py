"""Enumerate row-arrangement obstruction strata for three exterior dyads."""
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
def rk(M):
    if not M.rows or not M.cols:return 0
    return fmpq_mat([[str(v)for v in l]for l in M.tolist()]).rref()[1]
def meet(A,B):
    K=ker(A.T.row_join(-B.T))
    return (A.T*K[:A.rows,:]).T
W=list(map(rq,A['cut_rows']))
records={}
for I in itertools.combinations(range(len(W)),4):
    T=sp.Matrix.vstack(*[W[i]for i in I])
    K=ker(T.T)
    if K.cols<2:continue
    D=[];j=0;legs=[]
    for i in I:
        V=K[j:j+W[i].rows,:]
        D.append(rk(V));legs.append(w((V.T*W[i])[:,:]));j+=W[i].rows
    if not all(D):continue
    records[I]=[K.cols,D]
print('all legs supported in quartet kernel dim≥2',len(records),sorted(records.items()),flush=True)
triples=[]
for k,(i,j,C) in enumerate(A['pairs']):
    C=rq(C)
    R=[]
    for p,q in itertools.combinations((k for k in range(len(W))if k not in (i,j)),2):
        Tot=sp.Matrix.vstack(W[p],W[q])
        R0=meet(C,Tot)
        if rk(R0):
            R.append([[p,q],w(R0),rk(meet(C,W[p])),rk(meet(C,W[q]))])
    triples.append(dict(pair=[i,j],rows=w(C),remaining_split=R))
    print('repeat',[i,j],len(R),R,flush=True)
with Path('FMM-A1183-three-external-coefficient-planes.json').open('x')as file:
    json.dump(dict(all_supported_quartets=[[list(k),v]for k,v in sorted(records.items())],repeat_relations=triples),
             file,separators=(',',':'));file.write('\n')
